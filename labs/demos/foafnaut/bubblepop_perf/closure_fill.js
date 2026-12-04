// Loops of a function that defines inner functions: the shape of the audio score of the iOS
// ident page (tools/ios/pages/foafnaut-ident-sound-noconv.html, `score`), issue 1398. The
// function makes closures, so the register machine does not compile it as a whole; its `for`
// loops fill three Float32Arrays of 96,000, 72,000 and 72,000 samples through calls of the
// inner functions.
function score(sr) {
  var seed = 2525, i, c, s = 0;
  function rand() { seed = seed * 16807 % 2147483647; return seed / 2147483647; }
  function decay(i) { return Math.exp(-i / sr / .3); }
  var nd = new Float32Array(sr * 2);
  for (i = 0; i < nd.length; i++) nd[i] = rand() * 2 - 1;
  for (c = 0; c < 2; c++) {
    var id = new Float32Array(Math.floor(sr * 1.5)), y = 0;
    for (i = 0; i < id.length; i++) { y += .3 * (rand() * 2 - 1 - y); id[i] = y * decay(i); }
    for (i = 0; i < id.length; i += 97) s += id[i];
  }
  for (i = 0; i < nd.length; i += 101) s += nd[i];
  return s;
}
print(score(48000).toFixed(6));
