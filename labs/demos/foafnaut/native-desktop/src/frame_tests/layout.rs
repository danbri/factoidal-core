//! Test-only reader for WebRender.layoutSections. Production keeps these slices
//! binary and only materialises the scene words that the GPU consumes.
use super::*;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[derive(Debug)]
pub(super) struct BoxRecord {
    pub source: u64,
    pub rect: [f64; 4],
}

#[derive(Debug)]
pub(super) struct Glyph {
    pub index: u64,
    pub position: [f64; 3],
    pub cluster: [u64; 2],
}

#[derive(Debug)]
pub(super) struct Run {
    pub source: u64,
    pub font_size: f64,
    pub font: String,
    pub text: String,
    pub glyphs: Vec<Glyph>,
}

#[derive(Debug)]
pub(super) struct Link {
    pub source: u64,
    pub href: String,
    pub rect: [f64; 4],
}

#[derive(Debug)]
pub(super) struct Layout {
    pub boxes: Vec<BoxRecord>,
    pub runs: Vec<Run>,
    pub links: Vec<Link>,
}

struct Words<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Words<'_> {
    fn number(&mut self) -> Result<f64> {
        let end = self.at.checked_add(8).ok_or("layout word overflow")?;
        let bytes = self.bytes.get(self.at..end).ok_or("missing layout word")?;
        self.at = end;
        let number = f64::from_le_bytes(bytes.try_into()?);
        if !number.is_finite() {
            return Err("nonfinite layout number".into());
        }
        Ok(number)
    }

    fn natural(&mut self) -> Result<u64> {
        let number = self.number()?;
        if number < 0.0 || number.fract() != 0.0 || number > 9_007_199_254_740_991.0 {
            return Err("layout natural is not an exact safe integer".into());
        }
        Ok(number as u64)
    }

    fn count(&mut self) -> Result<usize> {
        Ok(usize::try_from(self.natural()?)?)
    }

    fn string(&mut self, text: &[u8]) -> Result<String> {
        let start = self.count()?;
        let length = self.count()?;
        let end = start.checked_add(length).ok_or("layout string overflow")?;
        let bytes = text
            .get(start..end)
            .ok_or("layout string outside section")?;
        Ok(std::str::from_utf8(bytes)?.to_owned())
    }

    fn rect(&mut self) -> Result<[f64; 4]> {
        Ok([
            self.number()?,
            self.number()?,
            self.number()?,
            self.number()?,
        ])
    }
}

fn section<'a>(header: &Value, sections: &[&'a [u8]], key: &str) -> Result<&'a [u8]> {
    let index = usize::try_from(
        header["layout"][key]
            .as_u64()
            .ok_or("missing layout section index")?,
    )?;
    sections
        .get(index)
        .copied()
        .ok_or_else(|| "layout section index outside packet".into())
}

impl Layout {
    pub fn decode(header: &Value, sections: &[&[u8]]) -> Result<Self> {
        if header["webRender"]["layoutSections"] != true
            || ["boxes", "glyphRuns", "links"]
                .iter()
                .any(|key| header["webRender"].get(key).is_some())
        {
            return Err("binary layout still carries JSON arrays or has no section marker".into());
        }
        let numbers = section(header, sections, "section")?;
        let text = section(header, sections, "strings")?;
        if numbers.len() < 32 || !numbers.len().is_multiple_of(8) {
            return Err("invalid numeric layout section size".into());
        }
        let mut words = Words {
            bytes: numbers,
            at: 0,
        };
        let box_count = words.count()?;
        let run_count = words.count()?;
        let glyph_count = words.count()?;
        let link_count = words.count()?;
        let word_count = [
            (box_count, 5),
            (run_count, 7),
            (glyph_count, 6),
            (link_count, 7),
        ]
        .into_iter()
        .try_fold(4usize, |sum, (count, width)| {
            sum.checked_add(count.checked_mul(width)?)
        })
        .ok_or("layout record count overflow")?;
        if word_count.checked_mul(8) != Some(numbers.len()) {
            return Err("layout record counts do not match section length".into());
        }

        // No record capacity is allocated until all declared counts fit the
        // actual packet. A forged count cannot allocate ahead of that check.
        let mut boxes = Vec::with_capacity(box_count);
        for _ in 0..box_count {
            boxes.push(BoxRecord {
                source: words.natural()?,
                rect: words.rect()?,
            });
        }
        let mut runs = Vec::with_capacity(run_count);
        let mut run_counts = Vec::with_capacity(run_count);
        let mut glyphs_left = glyph_count;
        for _ in 0..run_count {
            let source = words.natural()?;
            let font_size = words.number()?;
            let font = words.string(text)?;
            let text = words.string(text)?;
            let count = words.count()?;
            glyphs_left = glyphs_left
                .checked_sub(count)
                .ok_or("run exceeds declared glyph count")?;
            runs.push(Run {
                source,
                font_size,
                font,
                text,
                glyphs: Vec::new(),
            });
            run_counts.push(count);
        }
        if glyphs_left != 0 {
            return Err("runs omit declared glyphs".into());
        }
        for (run, count) in runs.iter_mut().zip(run_counts) {
            run.glyphs.reserve_exact(count);
            for _ in 0..count {
                run.glyphs.push(Glyph {
                    index: words.natural()?,
                    position: [words.number()?, words.number()?, words.number()?],
                    cluster: [words.natural()?, words.natural()?],
                });
            }
        }
        let mut links = Vec::with_capacity(link_count);
        for _ in 0..link_count {
            links.push(Link {
                source: words.natural()?,
                href: words.string(text)?,
                rect: words.rect()?,
            });
        }
        if words.at != numbers.len() {
            return Err("unused layout numbers".into());
        }
        Ok(Self { boxes, runs, links })
    }

    /// Compare every semantic field, including all records after the first one.
    /// Source numbers and strings are exact. Only geometry passes through the
    /// reference JSON's existing six-decimal projection.
    pub fn compare(&self, web: &Value) -> Result<()> {
        let boxes = array(&web["boxes"], self.boxes.len(), "boxes")?;
        for (index, (actual, expected)) in self.boxes.iter().zip(boxes).enumerate() {
            let at = format!("box {index}");
            let expected = array(expected, 5, &at)?;
            natural(actual.source, &expected[0], &at)?;
            geometry_values(&actual.rect, &expected[1..], &at)?;
        }
        let runs = array(&web["glyphRuns"], self.runs.len(), "glyph runs")?;
        for (index, (actual, expected)) in self.runs.iter().zip(runs).enumerate() {
            let at = format!("run {index}");
            let object = expected.as_object().ok_or("glyph run is not an object")?;
            let keys = ["source", "size", "font", "text", "glyphs"];
            if object.len() != keys.len() || keys.iter().any(|key| !object.contains_key(*key)) {
                return Err(format!("{at}: unexpected glyph-run fields").into());
            }
            natural(actual.source, &expected["source"], &at)?;
            geometry(actual.font_size, &expected["size"], &at)?;
            string(&actual.font, &expected["font"], &at)?;
            string(&actual.text, &expected["text"], &at)?;
            let glyphs = array(&expected["glyphs"], actual.glyphs.len(), &at)?;
            for (index, (actual, expected)) in actual.glyphs.iter().zip(glyphs).enumerate() {
                let at = format!("{at}, glyph {index}");
                let expected = array(expected, 6, &at)?;
                natural(actual.index, &expected[0], &at)?;
                geometry_values(&actual.position, &expected[1..4], &at)?;
                natural(actual.cluster[0], &expected[4], &at)?;
                natural(actual.cluster[1], &expected[5], &at)?;
            }
        }
        let links = array(&web["links"], self.links.len(), "links")?;
        for (index, (actual, expected)) in self.links.iter().zip(links).enumerate() {
            let at = format!("link {index}");
            let expected = array(expected, 6, &at)?;
            natural(actual.source, &expected[0], &at)?;
            string(&actual.href, &expected[1], &at)?;
            geometry_values(&actual.rect, &expected[2..], &at)?;
        }
        Ok(())
    }
}

fn array<'a>(value: &'a Value, count: usize, at: &str) -> Result<&'a [Value]> {
    match value.as_array() {
        Some(values) if values.len() == count => Ok(values),
        _ => Err(format!("{at}: expected {count} entries, got {value}").into()),
    }
}

fn natural(actual: u64, expected: &Value, at: &str) -> Result<()> {
    if expected.as_u64() != Some(actual) {
        return Err(format!("{at}: integer {actual} differs from {expected}").into());
    }
    Ok(())
}

fn string(actual: &str, expected: &Value, at: &str) -> Result<()> {
    if expected.as_str() != Some(actual) {
        return Err(format!("{at}: string {actual:?} differs from {expected}").into());
    }
    Ok(())
}

fn geometry_values(actual: &[f64], expected: &[Value], at: &str) -> Result<()> {
    if actual.len() != expected.len() {
        return Err(format!("{at}: geometry field count differs").into());
    }
    for (index, (&actual, expected)) in actual.iter().zip(expected).enumerate() {
        geometry(actual, expected, &format!("{at}, coordinate {index}"))?;
    }
    Ok(())
}

fn geometry(actual: f64, expected: &Value, at: &str) -> Result<()> {
    let expected = expected.as_f64().ok_or("missing JSON geometry number")?;
    if !actual.is_finite() || !expected.is_finite() {
        return Err(format!("{at}: nonfinite geometry").into());
    }
    // The current Lean Float.toString runtime uses snprintf("%f"). Under the
    // ordinary nearest-even rounding mode that is this six-decimal projection.
    // The GPU scene writer uses a different, round-trip format: never use this
    // comparator for its f32 words. float_roundtrip preserves the JSON f64 bits.
    let projected: f64 = format!("{actual:.6}").parse()?;
    if projected.to_bits() != expected.to_bits() {
        return Err(format!(
            "{at}: binary {actual:?} projects to {projected:?}, JSON {expected:?}"
        )
        .into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> (Vec<f64>, Vec<u8>, Value) {
        let font = "Test 名";
        let text = "Café🙂";
        let href = "/café?q=🙂";
        let strings = format!("{font}{text}{href}").into_bytes();
        let numbers = vec![
            1.0,
            1.0,
            2.0,
            1.0,
            7.0,
            0.123456789,
            -0.0,
            80.5,
            20.75,
            8.0,
            12.375,
            0.0,
            font.len() as f64,
            font.len() as f64,
            text.len() as f64,
            2.0,
            11.0,
            0.125,
            -0.0,
            5.25,
            0.0,
            2.0,
            12.0,
            5.375,
            0.0,
            5.5,
            2.0,
            5.0,
            7.0,
            (font.len() + text.len()) as f64,
            href.len() as f64,
            0.125,
            9.5,
            10.75,
            12.25,
        ];
        let expected = json!({
            "boxes":[[7,0.123457,-0.0,80.5,20.75]],
            "glyphRuns":[{"source":8,"size":12.375,"font":font,"text":text,
                "glyphs":[[11,0.125,-0.0,5.25,0,2],[12,5.375,0.0,5.5,2,5]]}],
            "links":[[7,href,0.125,9.5,10.75,12.25]],
        });
        (numbers, strings, expected)
    }

    fn bytes(numbers: &[f64]) -> Vec<u8> {
        numbers
            .iter()
            .flat_map(|number| number.to_le_bytes())
            .collect()
    }

    fn header() -> Value {
        json!({"webRender":{"layoutSections":true},"layout":{"section":0,"strings":1}})
    }

    #[test]
    fn layout_reader_retains_utf8_fractional_coordinates_and_every_record_field() -> Result<()> {
        let (numbers, text, reference) = fixture();
        let layout = Layout::decode(&header(), &[&bytes(&numbers), &text])?;
        layout.compare(&reference)?;
        assert_eq!(layout.boxes[0].rect[0].to_bits(), 0.123456789f64.to_bits());
        assert_eq!(layout.boxes[0].rect[1].to_bits(), (-0.0f64).to_bits());
        assert_eq!(layout.runs[0].text, "Café🙂");
        assert_eq!(layout.runs[0].glyphs[1].cluster, [2, 5]);

        for (pointer, replacement) in [
            ("/boxes/0/0", json!(8)),
            ("/boxes/0/1", json!(0.123458)),
            ("/glyphRuns/0/font", json!("wrong")),
            ("/glyphRuns/0/text", json!("Café")),
            ("/glyphRuns/0/glyphs/1/5", json!(6)),
            ("/links/0/1", json!("/other")),
            ("/links/0/3", json!(10.5)),
        ] {
            let mut changed = reference.clone();
            *changed.pointer_mut(pointer).unwrap() = replacement;
            assert!(
                layout.compare(&changed).is_err(),
                "missed changed field {pointer}"
            );
        }
        Ok(())
    }

    #[test]
    fn layout_reader_refuses_malformed_counts_ranges_and_truncated_sections() {
        let (numbers, text, _) = fixture();
        let valid = bytes(&numbers);
        for length in [0, 8, 31, valid.len() - 1, valid.len() - 8] {
            assert!(Layout::decode(&header(), &[&valid[..length], &text]).is_err());
        }
        for (index, value) in [
            (0, -1.0),
            (0, 1.5),
            (0, f64::INFINITY),
            (0, f64::NAN),
            (0, 1e18),
            (0, 1_125_899_906_842_624.0),
            (5, f64::NAN),
            (15, 3.0),
            (15, 1.0),
            (11, 6.0),
            (12, 1e10),
            (13, 1e10),
            (14, 1e10),
            (29, 1e10),
        ] {
            let mut malformed = numbers.clone();
            malformed[index] = value;
            assert!(
                Layout::decode(&header(), &[&bytes(&malformed), &text]).is_err(),
                "word {index}={value}"
            );
        }
        let mut wrong_index = header();
        wrong_index["layout"]["section"] = json!(2);
        assert!(Layout::decode(&wrong_index, &[&valid, &text]).is_err());
        let mut still_json = header();
        still_json["webRender"]["boxes"] = json!([]);
        assert!(Layout::decode(&still_json, &[&valid, &text]).is_err());
    }

    #[test]
    fn geometry_projection_matches_six_decimals_ties_and_signed_zero() -> Result<()> {
        for (number, decimal) in [
            (0.0078125, "0.007812"),
            (-0.0078125, "-0.007812"),
            (0.007812500000000001, "0.007813"),
            (0.0, "0.000000"),
            (-0.0, "-0.000000"),
        ] {
            geometry(number, &serde_json::from_str(decimal)?, decimal)?;
        }
        assert!(geometry(0.0078125, &json!(0.007813), "next decimal").is_err());
        assert!(geometry(0.0, &json!(-0.0), "positive zero").is_err());
        assert!(geometry(-0.0, &json!(0.0), "negative zero").is_err());
        Ok(())
    }
}
