# Unicode CLDR 49 (subset)

- Source: https://unicode.org/Public/cldr/49/cldr-common-49.zip
- SHA-256 of the archive: 78403d8d6fb1fed6e208bf9001bf5be00bb5abfd9f8110dae062bf49309d6a89
- Licence: Unicode License v3 (`LICENSE`, copied unmodified from the archive).
- Files are copied unmodified.

## What is here

The files that `tools/intl/gen-tag-data.py` reads to write
`formal/lean4/L4Factoidal/Intl/TagData.lean` (Intl language tags, issue
https://github.com/danbri/factoidal-core/issues/1548, plan
`docs/designissues/2026-11-16-bubblepopjs-intl-plan.md`):

- `common/supplemental/supplementalMetadata.xml`: language, script, territory, variant and
  subdivision aliases.
- `common/supplemental/likelySubtags.xml`: likely subtags (Intl.Locale maximize and minimize).
- `common/supplemental/supplementalData.xml`: calendar preferences, hour cycles and week data by
  region (Intl.Locale getCalendars, getHourCycles, getWeekInfo).
- `common/bcp47/*.xml`: the keys and types of the `-u-` and `-t-` extensions and their aliases,
  and the time zones by region.
- `common/properties/scriptMetadata.txt`: the direction of each script (getTextInfo).

Regenerate: `python3 tools/intl/gen-tag-data.py`.
