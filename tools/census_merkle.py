#!/usr/bin/env python3
"""Estimate distinct Merkle nodes from written openings; not a Lean bound."""
import csv
import json
import math
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'evidence/census'

def shape(s):
    return s[0],s[1][0],s[1][1][0],s[1][1][1]

def occupancy(n,h):
    if h==0: return float(n>0)
    return -(2**h)*math.expm1(n*math.log1p(-2.**(-h)))

def main():
    rounds=json.loads((OUT/'openings-evaluated.json').read_text())
    off=0
    for b in json.loads((OUT/'link-evaluated.json').read_text()):
        for r in b['rounds']:
            rounds.append(dict(r,arm='link',chain=1,round=off));off+=1
    rows=[]
    for r in rounds:
        e=r['entry'][1]
        opens=[(s['shape'],s['count'],s['salt'],f'stored:{s["item"]}',s['lo']) for s in r['stored']]
        opens += [(s,e[7],40,'own-or-carried',0) for s in r['opens']]
        for sh,n,salt,src,lo in opens:
            d,w,stored,tree=shape(sh)
            rem=(16+8*w)%128
            fill=0 if rem+salt<=128 else 128-rem
            leaf=(16+8*w+fill+salt+127)//128
            rows.append(dict(arm=r['arm'],chain=r['chain'],round=r['round'],name=r['entry'][0],
                depth=d,words=w,tree=tree,source=src,draw_start=lo,draws=n,salt=salt,
                leaf_compressions_each=leaf,leaf_compressions_upper=n*leaf,
                node_compressions_upper=n*d,
                expected_leaf_compressions=occupancy(n,d)*leaf,
                expected_node_compressions=sum(occupancy(n,h) for h in range(d))))
    totals={}
    for a in ['proof','key','link']:
        own=[r for r in rows if r['arm']==a]
        totals[a]={'openings':len(own)}
        for k in ['draws','leaf_compressions_upper','node_compressions_upper',
                  'expected_leaf_compressions','expected_node_compressions']:
            totals[a][k]=sum(r[k] for r in own)
    with (OUT/'merkle-cost.csv').open('w') as f:
        w=csv.DictWriter(f,lineterminator='\n',fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    (OUT/'merkle-cost.json').write_text(json.dumps(totals,indent=2)+'\n')
    print(json.dumps(totals,indent=2))
if __name__=='__main__':main()
