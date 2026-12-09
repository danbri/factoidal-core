"""Write the inline script of an HTML page to a file; print the number of lines before it
(the LINE_BASE of instrument.mjs). Usage: python3 extract.py PAGE.html OUT.js"""
import sys
h = open(sys.argv[1]).read(); a = h.index("<script>") + 8; b = h.rindex("</script>")
open(sys.argv[2], "w").write(h[a:b]); print(h[:a].count("\n"))
