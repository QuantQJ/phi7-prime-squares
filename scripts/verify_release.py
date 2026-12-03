#!/usr/bin/env python3
"""Fresh DAG build of all project modules against a pinned, cached Mathlib.
No previous candidate .olean directory is put on LEAN_PATH.
"""
from pathlib import Path
import argparse, concurrent.futures, hashlib, json, os, re, subprocess, time
p=argparse.ArgumentParser();p.add_argument('--mathlib-project',type=Path,required=True);p.add_argument('--lean',type=Path,required=True);p.add_argument('--jobs',type=int,default=4);p.add_argument('--resume',action='store_true');a=p.parse_args()
root=Path(__file__).resolve().parents[1];out=root/'.release-build';out.mkdir(exist_ok=True)
version=subprocess.check_output([str(a.lean),'--version'],text=True).strip()
if '4.35.0' not in version:raise RuntimeError('Wrong Lean version: '+version)
mathlib_rev=subprocess.check_output(['git','-C',str(a.mathlib_project/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip()
if mathlib_rev!='56a005855ea17e0b0958f73ec801ae140b0a1679':raise RuntimeError('Mathlib revision does not match the pinned release')
sources={}
for folder in [root/'phi7-lean-artifact',root/'lean-additions']:
 for f in folder.glob('*.lean'):
  if f.stem=='lakefile':continue
  if f.stem in sources:raise RuntimeError('Duplicate module '+f.stem)
  sources[f.stem]=f
imports={n:[i for line in f.read_text().splitlines() if line.startswith('import ') for i in line[7:].split()] for n,f in sources.items()}
for n,im in imports.items():
 for i in im:
  if i.startswith('Candidate') and i not in sources:raise RuntimeError(f'{n}: missing {i}')
deps={n:set(im)&sources.keys() for n,im in imports.items()}
paths=[out]+list((a.mathlib_project/'.lake/packages').glob('*/.lake/build/lib/lean'))
env=dict(os.environ,LEAN_PATH=':'.join(map(str,paths)))
allowed={'propext','Classical.choice','Quot.sound'}
def run(n):
 f=sources[n]; before=hashlib.sha256(f.read_bytes()).hexdigest();t=time.time()
 r=subprocess.run([str(a.lean),'-o',str(out/(n+'.olean')),str(f)],cwd=root,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (out/(n+'.log')).write_text(r.stdout)
 reports=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',r.stdout)
 axioms={x.strip() for group in reports for x in group.split(',') if x.strip()}
 changed=before!=hashlib.sha256(f.read_bytes()).hexdigest()
 build_ok=r.returncode==0 and not changed and not (axioms-allowed) and 'error:' not in r.stdout
 good=build_ok and 'warning:' not in r.stdout
 return {'module':n,'source':str(f.relative_to(root)),'sha256':before,'exit':r.returncode,'clean':good,'build_ok':build_ok,'axioms':sorted(axioms),'audit_reports':len(reports),'seconds':round(time.time()-t,2),'log':str((out/(n+'.log')).relative_to(root))}
pending=set(sources);done=set();running={};results=[];failed=False
if a.resume and (root/'release-verification.json').exists():
 old=json.loads((root/'release-verification.json').read_text())
 candidates={r['module']:r for r in old['modules'] if r['exit']==0 and r.get('build_ok',r['clean']) and r['sha256']==hashlib.sha256(sources[r['module']].read_bytes()).hexdigest() and (out/(r['module']+'.olean')).exists()}
 while True:
  ready=[n for n in candidates if n not in done and deps[n]<=done]
  if not ready:break
  for n in ready:done.add(n);pending.remove(n);results.append(candidates[n])
 print('RESUMED',len(done),'unchanged verified modules',flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
 while pending or running:
  ready=sorted(n for n in pending if deps[n]<=done)
  for n in ready[:max(0,a.jobs-len(running))]:
   if failed:break
   pending.remove(n);running[ex.submit(run,n)]=n
  if not running:
   if pending and not failed:raise RuntimeError('Dependency cycle')
   break
  finished,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
  for future in finished:
   n=running.pop(future);r=future.result();results.append(r)
   print(('PASS' if r['clean'] else 'FAIL'),n,r['seconds'],'seconds',flush=True)
   if r['build_ok']:done.add(n)
   else:failed=True;print((out/(n+'.log')).read_text(),flush=True)
logdir=root/'verification-logs';logdir.mkdir(exist_ok=True)
for r in results:
 source_log=out/(r['module']+'.log')
 (logdir/(r['module']+'.txt')).write_text(source_log.read_text())
 r['log']=str((logdir/(r['module']+'.txt')).relative_to(root))
manifest={'scope':'Fresh compilation of every release Lean source; cached pinned Mathlib only','lean':str(a.lean),'lean_version':version,'mathlib_revision':mathlib_rev,'mathlib_project':str(a.mathlib_project),'total_sources':len(sources),'completed':len(results),'success':not failed and len(done)==len(sources) and all(r['clean'] for r in results),'modules':results}
(root/'release-verification.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('RELEASE BUILD', 'PASS' if manifest['success'] else 'FAIL',len(done),'/',len(sources),flush=True)
raise SystemExit(0 if manifest['success'] else 1)
