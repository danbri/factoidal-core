import {strict as assert} from "node:assert";
import {requestScriptPlan} from "./native_script_plan.ts";

const request = {setting: "quickjs", scripts: 1, host: "native", unavailable: "guest missing"};

Deno.test("scriptPlan transports the engine's answer unchanged", async () => {
  const plan = {engine: "quickjs", name: "QuickJS-NG", run: false, marker: "JS REFUSED", notice: "guest missing"};
  const reply = await requestScriptPlan(async input => {
    assert.equal(input, request);
    return plan;
  }, request);
  assert.equal(reply, plan);
});

for (const message of ["unknown document operation", "engine worker stopped"]) {
  Deno.test(`scriptPlan reports ${message} and its operation name`, async () => {
    let calls = 0;
    const cause = new Error(message);
    await assert.rejects(requestScriptPlan(async () => {
      calls++;
      throw cause;
    }, request), error => {
      assert(error instanceof Error);
      assert.equal(error.message, `scriptPlan: ${message}`);
      assert.equal(error.cause, cause);
      return true;
    });
    assert.equal(calls, 1);
  });
}
