// The Lean document engine selects the bundled fallback faces. This host moves bytes.
import type {HTMLEngine} from "./native_html_engine.ts";
import {sha256Hex} from "./native_html_document.ts";

/** A fallback font as a file path and the family Lean names it by. */
export type FallbackFont={path:string;family:string;sha256:string};
/** What loading one font answered: the fonts the engine holds, or why it did not load. */
export type FontAnswer={family:string;fonts?:number;error?:string};

const fontsDir=new URL("../../../third_party/fonts/",import.meta.url);
/** The file of a table path ('./fonts/noto-sans-thai/…' or a coverage file). */
export function fontFilePath(tablePath:string):string {
  if(!tablePath.startsWith("./fonts/"))throw new Error(`Not a fallback font table path: ${tablePath}`);
  return decodeURIComponent(new URL(tablePath.slice("./fonts/".length),fontsDir).pathname);
}

/** Fallback fonts into one engine, in order, each read as bytes (no Base64). Used by the
engine worker, and by the main-thread engine when it lays pages out. */
export async function loadFallbackFonts(engine:HTMLEngine,fonts:FallbackFont[]):Promise<FontAnswer[]> {
  const answers:FontAnswer[]=[];
  for(const font of fonts){
    try{
      const bytes=await Deno.readFile(font.path);
      if(await sha256Hex(bytes)!==font.sha256)throw new Error("bundled font checksum mismatch");
      answers.push({family:font.family,fonts:(await engine.fontLoadBytes(bytes,font.family,font.sha256,true)).fonts});
    }
    catch(error){answers.push({family:font.family,error:String(error instanceof Error?error.message:error)});}
  }
  return answers;
}

/** What a page's fonts came to: the families loaded and failed, and every font now held. */
export type PageFonts={loaded:string[];failed:string[];held:FallbackFont[]};

/** Track the faces in flight or loaded for one engine. */
export function fallbackFontHost(load:(fonts:FallbackFont[])=>Promise<FontAnswer[]>,
    plan:(source:string)=>Promise<{fonts:FallbackFont[]}>|{fonts:FallbackFont[]}) {
  const held:FallbackFont[]=[],families=new Set<string>();
  /** Load the fonts that are not held, in order. */
  const add=async(fonts:FallbackFont[]):Promise<PageFonts>=>{
    const wanted=fonts.filter(font=>!families.has(font.family));
    if(!wanted.length)return {loaded:[],failed:[],held:[...held]};
    for(const font of wanted){families.add(font.family);held.push(font);}
    const answers=await load(wanted);
    const failed=answers.filter(answer=>answer.error).map(answer=>answer.family);
    for(const family of failed){families.delete(family);held.splice(held.findIndex(font=>font.family===family),1);}
    return {loaded:wanted.map(font=>font.family).filter(family=>!failed.includes(family)),failed,held:[...held]};
  };
  return {
    add,
    /** The fonts held, in the order they went in. */
    held:()=>[...held],
    /** Load the fonts the page needs that are not held. */
    async page(source:string):Promise<PageFonts> {
      const {fonts}=await plan(source);
      return await add(fonts.map(font=>({...font,path:fontFilePath("./fonts/"+font.path)})));
    },
  };
}
