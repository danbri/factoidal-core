import SVGRaster
namespace NativeSVGCSSIntegrationTests
private def check (b : Bool) (label : String) : IO Unit := unless b do throw (IO.userError label)
private def wrap (body : String) := "<svg xmlns='http://www.w3.org/2000/svg' width='100' height='100'>"++body++"</svg>"
private def sample (body : String) := NativeSVG.sample (wrap body) 0 0 5 5
private def green := "{\"rgb\":[0,128,0]}"
private def red := "{\"rgb\":[255,0,0]}"
def run : IO Unit := do
  check (sample "<style>rect { fill: green }</style><rect width='20' height='20' fill='red'/>" == green) "stylesheet must beat presentation"
  check (sample "<style>rect { fill: red }</style><rect width='20' height='20' style='fill: green'/>" == green) "inline must beat stylesheet"
  check (sample "<style>rect {fill: red} rect {fill: green}</style><rect width='20' height='20'/>" == green) "source order"
  check (sample "<rect width='20' height='20'/><style>rect {fill:green}</style>" == green) "late stylesheet"
  check (sample "<style>g {fill:green}</style><g><rect width='20' height='20'/></g>" == green) "inherited CSS fill"
  check (sample "<g fill='green'><rect width='20' height='20' style='fill:inherit'/></g>" == green) "inline inherit"
  check (sample "<style type='text/css' media='all'><![CDATA[rect {fill:red}]]></style><rect width='20' height='20'/>" == red) "type/media/CDATA"
  check (sample "<rect width='20' height='20' style='fill:red;opacity:1'/>" == red) "shape CSS opacity"
  -- The flat sample API deliberately refuses grouped scenes; use the actual CPU compositor.
  match NativeSVG.parse "<svg xmlns='http://www.w3.org/2000/svg' width='4' height='4'><g style='opacity:0.5'><rect width='4' height='4' fill='red'/><rect width='4' height='4' fill='blue'/></g></svg>" 4 4 with
  | .error e => throw (IO.userError ("CSS group opacity refused: " ++ e))
  | .ok scene =>
    check scene.hasOpacityScopes "CSS group opacity must preserve the group scope"
    let pixels := scene.rgba
    check (pixels.size == 64) "CSS group opacity RGBA size"
    let i := 4 * (1 * 4 + 1)
    check (pixels[i]! == 128 && pixels[i+1]! == 128 && pixels[i+2]! == 255 && pixels[i+3]! == 255)
      "CSS group opacity must composite overlapping children once"
  for body in ["<style media='screen'>rect {fill:red}</style>","<style type='text/plain'>rect {fill:red}</style>","<style>rect {fill:red !important}</style>","<g style='opacity:0.5px'><rect width='20' height='20'/></g>"] do
    check (!(NativeSVG.parse (wrap body)).isOk) ("unsupported CSS silently admitted: " ++ body)
  check ((NativeSVG.parse (wrap "<style>rect {fill:invalid;fill:green}</style><circle r='4'/>")).isOk)
    "unmatched invalid CSS rule must not affect or reject another element"
  check (!(NativeSVG.parse (wrap "<style>rect {fill:invalid;fill:green}</style><rect width='20' height='20'/>")).isOk)
    "matched invalid CSS declaration must be refused by the strict SVG profile"
  for file in ["percentage.svg", "percentage-attribute.svg"] do
    let xml ← IO.FS.readFile ("../../tests/external/svg/upstream/svg/painting/reftests/"++file)
    match NativeSVG.parse xml 800 600 with
    | .ok _ => pure ()
    | .error e => throw (IO.userError ("unchanged percentage fixture refused: "++e))
  IO.println "PASS SVG CSS cascade, inheritance, type/media/refusal boundaries; unchanged WPT percentage fixture admission"
end NativeSVGCSSIntegrationTests
#eval NativeSVGCSSIntegrationTests.run
