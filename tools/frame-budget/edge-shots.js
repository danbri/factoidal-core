// node tools/frame-budget/edge-shots.js PAGE.html OUTDIR
// Pictures of a page in Chromium (Playwright) at 402x778, device scale 3, at 1.5, 3, 8, 15, 24
// and 32 s after load, for tools/frame-budget/edge-share.py. Not an engine measurement.
const { chromium } = require('playwright');
(async () => {
  const page_path = process.argv[2], out = process.argv[3];
  const browser = await chromium.launch();
  const ctx = await browser.newContext({ viewport: { width: 402, height: 778 }, deviceScaleFactor: 3 });
  const page = await ctx.newPage();
  await page.goto('file://' + page_path);
  const t0 = Date.now();
  for (const t of [1500, 3000, 8000, 15000, 24000, 32000]) {
    const wait = t - (Date.now() - t0);
    if (wait > 0) await page.waitForTimeout(wait);
    await page.screenshot({ path: `${out}/shot-${t}.png` });
    console.log('shot', t, Date.now() - t0);
  }
  await browser.close();
})();
