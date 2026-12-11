#!/usr/bin/env python3
"""Recheck every census theorem body separately and record kernel profiler time.

Run after building Census.Axioms. Sequential, at most one Lean subprocess.
Process wall time/RSS include imports; profiler type-checking time does not.
Abort on any failure, including a resource failure. Never retry or raise limits.
"""
import csv
import hashlib
import json
import re
import resource
import subprocess
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
LOG=ROOT.parent/'logs/census-ties'
OUT=ROOT/'evidence/census'
OPENS={'Proof':'VerifiableInference.Desc VerifiableInference.PlanWritten',
       'Key':'VerifiableInference.Desc OnBytes OnBytes.Params',
       'Link':'VerifiableInference.Desc','Draws':''}

def seconds(n,unit):
    return float(n)*{'ms':.001,'s':1,'m':60}[unit]

def main():
    LOG.mkdir(exist_ok=True)
    resource.setrlimit(resource.RLIMIT_AS,(19922944*1024,19922944*1024))
    rows=[]
    for mod in OPENS:
        text=(ROOT/f'FlashVerify/Census/{mod}.lean').read_text()
        for m in re.finditer(r'^theorem (\w+)\b',text,re.M):
            name=m[1]
            body=text[m.start():].split('\n\n',1)[0]
            assert ':=' in body
            src=(f'import FlashVerify.Census.{mod}\n'
                 'set_option autoImplicit false\nset_option relaxedAutoImplicit false\n'
                 'set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n'
                 'set_option Elab.async false\nset_option profiler true\nset_option profiler.threshold 0\n'
                 'namespace FlashVerify.Census\n')
            if OPENS[mod]:src+='open '+OPENS[mod]+'\n'
            src+=body.replace('theorem '+name,'theorem measured_'+name,1)+'\nend FlashVerify.Census\n'
            p=LOG/(name+'.lean');p.write_text(src)
            print('Checking '+name,flush=True)
            with (LOG/(name+'.log')).open('w') as f:
                ret=subprocess.run(['/usr/bin/time','-f','%e %M','-o',str(LOG/(name+'.time')),
                   'lake','env','lean','--tstack=262144',str(p)],cwd=ROOT,stdout=f,stderr=subprocess.STDOUT)
            if ret.returncode:raise SystemExit(f'Stopped at {name}, exit {ret.returncode}; see {LOG}')
            log=(LOG/(name+'.log')).read_text()
            assert 'sorry' not in log and 'error:' not in log
            cumulative=log.split('cumulative profiling times:')[-1]
            k=re.search(r'^\s*type checking\s+([\d.e+-]+)(ms|s|m)\s*$',cumulative,re.M)
            assert k,(name,cumulative)
            wall,rss=(LOG/(name+'.time')).read_text().split()
            rows.append(dict(theorem='FlashVerify.Census.'+name,module=mod,
                kernel_type_check_seconds=seconds(k[1],k[2]),process_wall_seconds=float(wall),
                process_peak_rss_KiB=int(rss),body_sha256=hashlib.sha256(body.encode()).hexdigest(),
                status='passed; original body rechecked under measured_ name'))
            (OUT/'kernel-measurements.json').write_text(json.dumps(rows,indent=2)+'\n')
            with (OUT/'kernel-measurements.csv').open('w') as f:
                w=csv.DictWriter(f,lineterminator='\n',fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    print(f'{len(rows)} independent theorem checks passed',flush=True)

if __name__=='__main__':main()
