"""Mock POSIX process cleanup controls; no client execution or protocol claim."""
import json, os, pathlib, sys, tempfile, time
from importlib import import_module
runner = import_module(sys.argv[1])

def check():
    outcomes = []
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        inp = folder / 'input.json'; inp.write_bytes(b'[]')
        binary = folder / 'mock'; binary.touch(); binary.chmod(0o700)
        for name, rc, expected_rc, linger in [('success',0,0,True),('expected-refusal',2,2,True),('unexpected-exit',7,0,True),('closed-pipes-leader',0,0,False)]:
            marker, ready, release = (folder / (name + suffix) for suffix in ('.marker','.ready','.release'))
            body = f'''if os.fork() == 0:
    os.close(1); os.close(2)
    pathlib.Path({str(ready)!r}).touch()
    deadline = time.monotonic()+4
    while not pathlib.Path({str(release)!r}).exists() and time.monotonic()<deadline:
        time.sleep(.01)
    if pathlib.Path({str(release)!r}).exists():
        pathlib.Path({str(marker)!r}).touch()
    os._exit(0)
deadline=time.monotonic()+2
while not pathlib.Path({str(ready)!r}).exists() and time.monotonic()<deadline:
    time.sleep(.01)
assert pathlib.Path({str(ready)!r}).exists()
print('[]', flush=True)
os._exit({rc})
''' if linger else '''print('[]', flush=True)
os.close(1); os.close(2)
time.sleep(0.1)
os._exit(0)
'''
            binary.write_text('#!'+sys.executable+'\nimport os, sys, time, pathlib\n'+body)
            try:
                result=runner.run_pinned(binary,runner.sha_file(binary),[],inp,b'[]',expected_rc=expected_rc,timeout=3)
                assert rc==expected_rc and result==(rc,b'[]\n'),(name,result)
            except runner.ProcessFailure as e:
                assert rc!=expected_rc and str(e)=='unexpected exit status',(name,str(e))
            if linger:
                assert ready.exists()
                release.touch()
                deadline=time.monotonic()+.6
                while not marker.exists() and time.monotonic()<deadline:
                    time.sleep(.01)
            outcomes.append({'case':name,'descendant_survived':marker.exists()})
    print(json.dumps(outcomes,sort_keys=True))
    expected=[True,True,True,False] if sys.argv[1]=='pinned_process_baseline' else [False]*4
    assert [x['descendant_survived'] for x in outcomes]==expected

if __name__=='__main__':check()
