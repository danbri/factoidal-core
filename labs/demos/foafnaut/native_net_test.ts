// The desktop host's page requests (native_net.ts): a wire with `address` goes to that
// address and to no other, for http and https (the name is never resolved), a redirect is
// not followed, a name under .invalid resolves to nothing. Local servers only; the https case
// makes a throwaway certificate with openssl and is skipped without it.
// deno test --allow-net --allow-run --allow-read --allow-write labs/demos/foafnaut/native_net_test.ts
import {netAnswer,netResponse,pinnedHTTPSBatch,socketAct,socketOpen,socketRead} from "./native_net.ts";
import {Downloaded,readSource} from "./native_html_document.ts";

function assert(c:unknown,m:string):asserts c{if(!c)throw new Error(m);}
const text=(b?:string)=>b===undefined?"":new TextDecoder().decode(Uint8Array.from(atob(b),c=>c.charCodeAt(0)));

Deno.test("pinned http goes to the given address; the name is not resolved", async()=>{
  const seen:string[]=[];
  const server=Deno.serve({hostname:"127.0.0.1",port:0,onListen(){}},req=>{
    seen.push(req.headers.get("host")??"");
    return new URL(req.url).pathname==="/r"?new Response(null,{status:302,headers:{location:"/x"}}):new Response("pinned ok",{headers:{"x-a":"1"}});
  });
  try{
    const port=server.addr.port;
    const a=await netAnswer({id:1,method:"GET",url:`http://pinned.invalid:${port}/x`,headers:[["x-q","1"]],address:"127.0.0.1",port});
    assert(a.status===200&&text(a.bodyBase64)==="pinned ok",`answer ${JSON.stringify(a)}`);
    assert(seen[0]===`pinned.invalid:${port}`,`Host ${seen[0]}`);
    const r=await netAnswer({id:2,method:"GET",url:`http://pinned.invalid:${port}/r`,headers:[],address:"127.0.0.1",port});
    assert(r.status===302&&seen.length===2,`redirect not followed: ${r.status} ${seen.length}`);
    // Without the address the name is resolved by fetch, and .invalid never resolves.
    const u=await netAnswer({id:3,method:"GET",url:`http://pinned.invalid:${port}/x`,headers:[]});
    assert(u.status===0&&seen.length===2,`unpinned name reached the server: ${u.status}`);
  }finally{await server.shutdown();}
});

Deno.test("a resolve-only wire sends nothing and answers addresses", async()=>{
  const a=await netAnswer({id:4,method:"",url:"http://no-such-name.invalid/",headers:[],resolve:true});
  assert(a.id===4&&Array.isArray(a.addresses)&&a.addresses.length===0&&a.status===undefined,`answer ${JSON.stringify(a)}`);
});

Deno.test("one HTTP response exposes redirect headers, cookies and a cancellable stream",async()=>{
  const signal=new AbortController();
  const server=Deno.serve({hostname:"127.0.0.1",port:0,onListen(){}},()=>{
    const headers=new Headers({location:"/unused"});
    headers.append("set-cookie","one=1; Expires=Wed, 09 Jun 2038 10:18:14 GMT");
    headers.append("set-cookie","two=2; HttpOnly");
    const body=new ReadableStream<Uint8Array>({start(c){c.enqueue(new Uint8Array([42]));}});
    return new Response(body,{status:302,headers});
  });
  try{
    const port=server.addr.port;
    const wire={id:1,method:"GET",url:`http://pinned.invalid:${port}/r`,headers:[],address:"127.0.0.1",port};
    await netResponse(wire,{timeoutMs:2000,signal:signal.signal},undefined,async response=>{
      assert(response.status===302,"transport followed the redirect");
      const [one,two,...more]=response.headers.getSetCookie();
      assert(one?.includes("Wed, 09 Jun")&&two==="two=2; HttpOnly"&&!more.length,"Set-Cookie fields did not survive separately");
      const reader=response.body!.getReader();
      try{
        const {value}=await reader.read();
        assert(value?.[0]===42,"response body was not available inside the lease");
        signal.abort();
        let aborted=false;
        try{await reader.read();}catch(error){aborted=error instanceof DOMException&&error.name==="AbortError";}
        assert(aborted,"caller cancellation did not stop the response body");
      }finally{reader.releaseLock();}
    });
  }finally{await server.shutdown();}
});

Deno.test("the document driver streams a download past the page limit",async()=>{
  const chunk=new Uint8Array(1024*1024);
  const dir=await Deno.makeTempDir();
  const server=Deno.serve({hostname:"127.0.0.1",port:0,onListen(){}},()=>{
    let remaining=17;
    const body=new ReadableStream<Uint8Array>({pull(c){if(remaining--)c.enqueue(chunk);else c.close();}});
    return new Response(body,{headers:{"content-disposition":'attachment; filename="page.bin"'}});
  });
  try{
    const url=`http://127.0.0.1:${server.addr.port}/`;
    try{
      await readSource(url,undefined,undefined,{downloads:dir,
        navigate:request=>request.action==="start"
          ?{id:1,wire:{id:1,method:"GET",url,headers:[]}}
          :{id:1,done:{status:200,statusClass:"ok",type:"",url}},
        decide:({disposition})=>{assert(disposition.includes("page.bin"),"lost attachment header");return {action:"save",name:"page.bin"};}});
      throw new Error("attachment became a page");
    }catch(error){
      assert(error instanceof Downloaded,"expected a saved download");
      assert(error.bytes===17*chunk.length&&(await Deno.stat(error.path)).size===error.bytes,"attachment was truncated");
    }
  }finally{await server.shutdown();await Deno.remove(dir,{recursive:true});}
});

Deno.test("a superseded document cancels its outstanding engine navigation",async()=>{
  const contacted=Promise.withResolvers<void>();
  const unblock=Promise.withResolvers<void>();
  const controller=new AbortController();
  const actions:string[]=[];
  const server=Deno.serve({hostname:"127.0.0.1",port:0,onListen(){}},async()=>{
    contacted.resolve();await unblock.promise;return new Response("late");
  });
  try{
    const url=`http://127.0.0.1:${server.addr.port}/`;
    const loading=readSource(url,controller.signal,undefined,{navigate:request=>{
      actions.push(`${request.action}:${request.id??""}`);
      return request.action==="start"?{id:7,wire:{id:7,method:"GET",url,headers:[]}}:{};
    }}).catch(error=>error);
    await Promise.race([contacted.promise,loading.then(error=>{throw error??new Error("load ended before reaching the server");})]);
    controller.abort();
    const error=await loading;
    assert(error instanceof DOMException&&error.name==="AbortError","superseded navigation did not abort");
    assert(actions.join(",")==="start:,cancel:7",`unexpected engine steps: ${actions}`);
  }finally{unblock.resolve();await server.shutdown();}
});

Deno.test("pinned https goes through the tunnel to the given address; TLS checks the name", async()=>{
  const dir=await Deno.makeTempDir();
  try{
    const run=(args:string[])=>new Deno.Command("openssl",{args,stdout:"null",stderr:"null"}).output().catch(()=>undefined);
    const ca=await run(["req","-x509","-newkey","rsa:2048","-nodes","-days","1","-subj","/CN=native_net_test CA","-keyout",`${dir}/ca.key`,"-out",`${dir}/ca.pem`]);
    if(!ca?.success){console.log("NOT RUN: openssl is needed for the https case");return;}
    await run(["req","-newkey","rsa:2048","-nodes","-subj","/CN=pinned.test","-keyout",`${dir}/k.pem`,"-out",`${dir}/r.csr`]);
    await Deno.writeTextFile(`${dir}/ext`,"subjectAltName=DNS:pinned.test\nbasicConstraints=CA:FALSE\n");
    const leaf=await run(["x509","-req","-in",`${dir}/r.csr`,"-CA",`${dir}/ca.pem`,"-CAkey",`${dir}/ca.key`,"-CAcreateserial","-days","1","-extfile",`${dir}/ext`,"-out",`${dir}/c.pem`]);
    assert(leaf?.success,"openssl could not sign the test certificate");
    const caPem=await Deno.readTextFile(`${dir}/ca.pem`),cert=await Deno.readTextFile(`${dir}/c.pem`),key=await Deno.readTextFile(`${dir}/k.pem`);
    const sockets=new Set<number>();
    const server=Deno.serve({hostname:"127.0.0.1",port:0,cert,key,onListen(){}},(req,info)=>{
      sockets.add((info.remoteAddr as Deno.NetAddr).port);
      return new Response("tls "+new URL(req.url).host);
    });
    try{
      const port=server.addr.port;
      const a=await netAnswer({id:5,method:"GET",url:`https://pinned.test:${port}/`,headers:[],address:"127.0.0.1",port},{caCerts:[caPem],timeoutMs:10000});
      assert(a.status===200&&text(a.bodyBase64)===`tls pinned.test:${port}`,`answer ${JSON.stringify(a)}`);
      // A name the certificate does not hold fails, though the address is the same.
      const b=await netAnswer({id:6,method:"GET",url:`https://other.test:${port}/`,headers:[],address:"127.0.0.1",port},{caCerts:[caPem],timeoutMs:10000});
      assert(b.status===0,`wrong name accepted: ${JSON.stringify(b)}`);
      const opts={caCerts:[caPem],timeoutMs:10000};
      const batch=pinnedHTTPSBatch(opts);
      const wire={id:7,method:"GET",url:`https://pinned.test:${port}/`,headers:[],address:"127.0.0.1",port};
      const before=sockets.size;
      try{
        for(let i=0;i<3;i++){
          const answer=await netAnswer({...wire,id:i},opts,batch);
          assert(answer.id===i&&answer.status===200&&text(answer.bodyBase64)===`tls pinned.test:${port}`,
            `wrong pooled response ${JSON.stringify(answer)}`);
        }
        assert(sockets.size===before+1,`expected one new connection, got ${sockets.size-before}`);
        const wrong=await netAnswer({...wire,url:`https://other.test:${port}/`},opts,batch);
        assert(wrong.status===0,`wrong name accepted in batch: ${JSON.stringify(wrong)}`);
        // a POST of the same key uses the same pooled connection (no cookies, no change to what is sent)
        const post=await netAnswer({...wire,method:"POST"},opts,batch);
        assert(post.status===200&&sockets.size===before+1,`pooled POST failed: ${JSON.stringify(post)} ${sockets.size-before}`);
      }finally{batch.close();}
      const oneShot=await netAnswer(wire,opts);
      assert(oneShot.status===200&&sockets.size===before+2,`ordinary fetch failed: ${JSON.stringify(oneShot)}`);
    }finally{await server.shutdown();}
  }finally{await Deno.remove(dir,{recursive:true});}
});

// A WebSocket connection (socketOpen, socketAct, socketRead) to a local echo server: the
// handshake fields and the frame are as Net.WebSocket writes them; this host only moves bytes.
Deno.test("socketOpen: the handshake's answer, a masked frame out and the echo back",async()=>{
  const ac=new AbortController();
  const server=Deno.serve({hostname:"127.0.0.1",port:0,signal:ac.signal,onListen(){}},req=>{
    const {socket,response}=Deno.upgradeWebSocket(req);
    socket.onmessage=e=>socket.send(e.data);
    return response;
  });
  try{
    const port=(server.addr as Deno.NetAddr).port;
    const key="dGhlIHNhbXBsZSBub25jZQ==";
    const {answer,socket}=await socketOpen({id:7,method:"WEBSOCKET",url:`ws://127.0.0.1:${port}/echo`,headers:[["Host",`127.0.0.1:${port}`],
      ["Upgrade","websocket"],["Connection","Upgrade"],["Sec-WebSocket-Key",key],["Sec-WebSocket-Version","13"],["Origin","http://127.0.0.1"]]});
    if(answer.status!==101||!socket)throw new Error(`no handshake: ${JSON.stringify(answer)}`);
    const accept=(answer.headers??[]).find(([n])=>n.toLowerCase()==="sec-websocket-accept")?.[1];
    if(accept!=="s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")throw new Error(`accept ${accept}`);
    // "Hello", masked with 37 fa 21 3d (RFC 6455 §5.7)
    const frame=new Uint8Array([0x81,0x85,0x37,0xfa,0x21,0x3d,0x7f,0x9f,0x4d,0x51,0x58]);
    let s="";for(const b of frame)s+=String.fromCharCode(b);
    socketAct(socket,{id:7,method:"WEBSOCKET-SEND",url:"",headers:[],bodyBase64:btoa(s)});
    let got=atob(answer.bodyBase64??"");
    while(got.length<7){const a=await socketRead(7,socket);if(a.status===0)break;got+=atob(a.bodyBase64??"");}
    const bytes=[...got].map(c=>c.charCodeAt(0));
    if(JSON.stringify(bytes.slice(0,7))!==JSON.stringify([0x81,0x05,0x48,0x65,0x6c,0x6c,0x6f]))throw new Error(`echo ${bytes}`);
    socketAct(socket,{id:7,method:"WEBSOCKET-CLOSE",url:"",headers:[]});
    await socket.writing;
  }finally{ac.abort();await server.finished;}
});
