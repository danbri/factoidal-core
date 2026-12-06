// Host adapter for WebRoute.lean. All link and address decisions come from the built-in
// engine's shellRoute operation. If an older engine does not provide that operation, routing
// is unavailable. This module has no JavaScript routing rules.
export function createRouter(call){
  let lean;
  const hasLean=()=>{
    if(lean===undefined){
      try{lean=call({op:'shellRoute',href:'foafnaut://graph',base:'',origin:'',pages:'',files:false}).route==='graph';}
      catch{lean=false;}
    }
    return lean;
  };
  return {
    route:request=>hasLean()?call({...request,op:'shellRoute'}):undefined,
    address:request=>hasLean()?call({...request,op:'shellRoute'}):undefined,
    get lean(){return hasLean();},
  };
}
