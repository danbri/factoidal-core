import type {ScriptPlan} from "./native_html_engine.ts";

type PlanRequest={setting:string;scripts:number;host:string;unavailable?:string};

/** Return the engine's plan. Keep the operation name with a transport or engine error. */
export async function requestScriptPlan(
  call: (request: PlanRequest) => ScriptPlan | Promise<ScriptPlan>,
  request: PlanRequest,
): Promise<ScriptPlan> {
  try {
    return await call(request);
  } catch (error) {
    const message = error instanceof Error ? error.message : String(error);
    throw new Error(`scriptPlan: ${message}`, {cause: error});
  }
}
