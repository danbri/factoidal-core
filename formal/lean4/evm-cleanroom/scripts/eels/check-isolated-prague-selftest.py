import copy, json, pathlib, subprocess, sys, tempfile
root=pathlib.Path(__file__).parent
rel='for_prague/ported_static/stSpecialTest/block504980/block504980.json'
tid='tests/ported_static/stSpecialTest/test_block504980.py::test_block504980[fork_Prague-state_test]'
report={'forks':['Prague'],'jobs':1,'counts':{'Prague':{'pass':1,'fail':0,'unsupported':0,'not-executed':0}},'evidenceProblems':[],'shards':[{'fork':'Prague','files':1,'timedOut':[],'nonzeroExit':[]}]}
rows=[{'file':rel,'id':tid,'fork':'Prague','index':0,'verdict':'pass'}]
mutations=[('clean',lambda r,c:None,0),('timeout',lambda r,c:(r['counts']['Prague'].update({'pass':0,'not-executed':1}),c[0].update(verdict='not-executed')),1),('wrong id',lambda r,c:c[0].update(id='other'),1),('wrong path',lambda r,c:c[0].update(file='other'),1),('wrong fork',lambda r,c:c[0].update(fork='Cancun'),1),('wrong index',lambda r,c:c[0].update(index=1),1),('wrong verdict',lambda r,c:c[0].update(verdict='unsupported'),1),('extra row',lambda r,c:c.append(c[0]),1),('missing row',lambda r,c:c.clear(),1),('evidence error',lambda r,c:r.update(evidenceProblems=['bad']),1),('timeout despite pass',lambda r,c:r['shards'][0].update(timedOut=[rel]),1),('nonzero despite pass',lambda r,c:r['shards'][0].update(nonzeroExit=[rel]),1),('wrong jobs',lambda r,c:r.update(jobs=2),1),('missing field',lambda r,c:r.pop('counts'),1),('extra shard',lambda r,c:r['shards'].append(r['shards'][0]),1)]
with tempfile.TemporaryDirectory() as td:
 p=pathlib.Path(td)
 for name,mut,expected in mutations:
  r,c=copy.deepcopy(report),copy.deepcopy(rows); mut(r,c)
  (p/'scoreboard.json').write_text(json.dumps(r));(p/'cases.jsonl').write_text('\n'.join(map(json.dumps,c)))
  a=subprocess.run([sys.executable,'-I',str(root/'check-isolated-prague.py'),td],capture_output=True)
  assert a.returncode==expected,(name,a.returncode,a.stderr)
  print(name,'OK')
 (p/'scoreboard.json').unlink()
 assert subprocess.run([sys.executable,'-I',str(root/'check-isolated-prague.py'),td],capture_output=True).returncode==1
 print('missing report OK')
