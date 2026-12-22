"""Executed mock controls only: no Lean binary, no protocol results."""
import json, pathlib, sys, tempfile, time, os
from pinned_process import run_pinned, strict_json, sha_file, ProcessFailure

def main():
    success=0; rejected=[]
    with tempfile.TemporaryDirectory() as d:
        d=pathlib.Path(d); path=d/'input.json'; binary=d/'mock'; data=b'[]'
        def setup(body):
            path.write_bytes(data)
            binary.write_text('#!'+sys.executable+'\nimport sys, os, time, pathlib\n'+body+'\n');binary.chmod(0o700)
            return sha_file(binary)
        def call(body,**kw):
            pin=setup(body)
            return run_pinned(binary,kw.pop('pin',pin),[],path,kw.pop('input_bytes',data),**kw)
        def accept(body,expected,**kw):
            nonlocal success
            rc,out=call(body,**kw);assert strict_json(out)==expected
            success+=1
        def reject(name,body,reason,**kw):
            try:call(body,**kw)
            except ProcessFailure as e:
                assert str(e)==reason,(name,str(e));rejected.append(name)
            else:raise AssertionError(name)
        accept('print("[]")',[])
        accept('print("[]"); sys.exit(2)',[],expected_rc=2)
        accept('sys.stdout.write("[0]")',[0],stdout_limit=3)
        accept('sys.stderr.write("x"*32); print("[]")',[],stderr_limit=32)
        reject('wrong digest','print("[]")','unqualified binary digest',pin='0'*64)
        reject('malformed digest','print("[]")','unqualified binary digest',pin='xx')
        reject('changed input before launch','print("[]")','input mismatch before launch',input_bytes=b'[1]')
        reject('nonzero exit','print("[]"); sys.exit(7)','unexpected exit status')
        reject('incorrect expected refusal exit','print("[]")','unexpected exit status',expected_rc=2)
        reject('signal termination','os.kill(os.getpid(), 15)','unexpected exit status')
        reject('timeout','time.sleep(3)','process timeout',timeout=.15)
        reject('closed pipes timeout','os.close(1); os.close(2); time.sleep(3)','process timeout',timeout=.15)
        reject('stdout one byte over','sys.stdout.write("[0]")','stdout limit',stdout_limit=2)
        reject('stderr one byte over','sys.stderr.write("x"*33); print("[]")','stderr limit',stderr_limit=32)
        reject('stdout flood','while True: os.write(1,b"x"*4096)','stdout limit',stdout_limit=8192)
        reject('stderr flood','while True: os.write(2,b"x"*4096)','stderr limit',stderr_limit=8192)
        reject('mutated input','pathlib.Path(sys.argv[-1]).write_bytes(b"[1]"); print("[]")','binary/input changed')
        reject('mutated executable','pathlib.Path(sys.argv[0]).write_text("changed"); print("[]")','binary/input changed')
        marker=d/'survived'; body=f'if os.fork()==0:\n time.sleep(0.7); pathlib.Path({str(marker)!r}).write_text("bad")\nelse:\n sys.exit(0)'
        reject('descendant holding pipes',body,'process timeout',timeout=.15)
        time.sleep(.8); assert not marker.exists(),'descendant survived timeout'
        # Strict JSON controls use actual mock process stdout, not the native client.
        for name,raw in [('duplicate',b'{"x":0,"x":1}'),('escaped duplicate',b'{"x":0,"\\u0078":1}'),('non-json constant',b'NaN'),('trailing value',b'[]{}'),('truncated',b'{'),('invalid UTF8',b'\xff'),('UTF16', '[]'.encode('utf-16')),('BOM',b'\xef\xbb\xbf[]')]:
            _,out=call(f'os.write(1,{raw!r})')
            try:strict_json(out)
            except ValueError:rejected.append(name)
            else:raise AssertionError(name)
    print(json.dumps(dict(mock_process_success=success,controls_rejected=len(rejected),controls=rejected,actual_native_executions=0),sort_keys=True))
if __name__=='__main__':main()
