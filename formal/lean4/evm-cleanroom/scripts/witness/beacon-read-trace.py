# Narrow independent test-only instruction trace, not a general EVM.
T=1710338236; A=0x000f3df6d732807ef1319fb7b8bb8522d0beac02
canonical=bytes.fromhex('3373fffffffffffffffffffffffffffffffffffffffe14604d57602036146024575f5ffd5b5f35801560495762001fff810690815414603c575f5ffd5b62001fff01545f5260205ff35b5f5ffd5b62001fff42064281555f359062001fff015500')
wrapper=bytes.fromhex('63'+T.to_bytes(4,'big').hex()+'5f526020602060205f73'+A.to_bytes(20,'big').hex()+'617530fa5f5260405fa000')
assert len(canonical)==97

def trace(code, caller, data, storage, depth=0):
    pc=gas=0; stack=[]; mem=bytearray(); logs=[]; cold=set()
    def pop(): return stack.pop()
    def expand(n):
        nonlocal gas
        old=len(mem)//32; new=max(old,(n+31)//32)
        gas+=3*(new-old)+(new*new//512-old*old//512)
        mem.extend(bytes(32*(new-old)))
    for _ in range(128):
        op=code[pc]; pc+=1
        if 0x5f<=op<=0x7f:
            n=op-0x5f; stack.append(int.from_bytes(code[pc:pc+n],'big')); pc+=n; gas+=2 if n==0 else 3
        elif op==0x33: stack.append(caller); gas+=2
        elif op==0x14: stack.append(int(pop()==pop())); gas+=3
        elif op==0x57:
            dest,cond=pop(),pop(); gas+=10
            if cond: assert code[dest]==0x5b; pc=dest
        elif op==0x36: stack.append(len(data)); gas+=2
        elif op==0x35: i=pop(); stack.append(int.from_bytes(data[i:i+32].ljust(32,b'\0'),'big')); gas+=3
        elif op==0x15: stack.append(int(pop()==0)); gas+=3
        elif op==0x5b: gas+=1
        elif 0x80<=op<=0x8f: stack.append(stack[-(op-0x7f)]); gas+=3
        elif op==0x90: stack[-1],stack[-2]=stack[-2],stack[-1]; gas+=3
        elif op==0x06: a,b=pop(),pop(); stack.append(a%b if b else 0); gas+=5
        elif op==0x01: stack.append((pop()+pop())%(1<<256)); gas+=3
        elif op==0x54:
            k=pop(); gas+=100 if k in cold else 2100; cold.add(k); stack.append(storage.get(k,0))
        elif op==0x52:
            i,v=pop(),pop(); expand(i+32); mem[i:i+32]=v.to_bytes(32,'big'); gas+=3
        elif op==0xfa:
            g,a,i,n,o,m=[pop() for _ in range(6)]; assert depth==0 and a==A and g==30000
            expand(max(i+n,o+m)); gas+=2600
            ok,ret,cost,_=trace(canonical,193,bytes(mem[i:i+n]),storage,1); assert cost<=g; gas+=cost
            mem[o:o+min(m,len(ret))]=ret[:m]; stack.append(int(ok))
        elif op==0xa0:
            i,n=pop(),pop(); expand(i+n); gas+=375+8*n; logs.append(bytes(mem[i:i+n]))
        elif op in (0xf3,0xfd):
            i,n=pop(),pop(); expand(i+n); return op==0xf3,bytes(mem[i:i+n]),gas,logs
        elif op==0: return True,b'',gas,logs
        else: raise AssertionError(hex(op))
    raise AssertionError('step bound')

for b in (0x19,0x20,None):
    index=T%8191
    slots={index:T if b else T-8191,index+8191:int.from_bytes(bytes([b])*32,'big') if b else 99,20000:42}
    ok,out,gas,logs=trace(wrapper,0x7e5f4552091a69125d5dfcb7b8c2659029395bdf,b'',slots)
    expected=(bytes(31)+b'\x01'+bytes([b])*32) if b else bytes(64)
    assert ok and out==b'' and logs==[expected]
    assert gas+21000==(28848 if b else 26732),(b,gas)
    print(b, gas+21000, logs[0].hex())
print('wrapper',wrapper.hex())
