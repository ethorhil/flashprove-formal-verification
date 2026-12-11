# rung order: S1 spec proofs, S2 chunk built+proven, S3 coverage, S4 premises closed, S5 join duty, S6 export+run
kinds = [
 # name, lane, plan hours, [S1..S6]
 ("K1","Encoding",52,[1.0,0.75,0.15,0.12,0.0,0.9]),
 ("K2","Encoding",61,[1.0,0.6,0.3,0.12,0.0,0.47]),
 ("K3","Lookup",86,[0.7,0.4,0.15,0.17,0.2,0.37]),
 ("K8","Lookup",70,[0.8,0.05,0.0,0.08,0.0,0.0]),
 ("K4","Layers",34,[0.5,0.6,0.2,0.21,0.05,0.5]),
 ("K5","Layers",66,[0.6,0.65,0.9,0.16,0.05,0.45]),
 ("K6","Head",27,[0.9,0.6,1.0,0.24,0.0,0.0]),
 ("K7","Head",4,[1.0,0.9,1.0,0.25,0.0,1.0]),
 ("K11","Head",16,[1.0,0.6,1.0,0.33,0.0,0.0]),
 ("K9","Batch",24,[0.9,0.15,0.0,0.05,0.0,0.0]),
 ("K10","Batch",25,[0.85,0.5,0.8,0.09,0.25,0.0]),
 ("K13","Batch",44,[0.9,0.4,0.2,0.1,0.0,0.1]),
 ("K12","Proximity",102,[0.9,0.25,0.11,0.14,0.1,0.0]),
 ("K14","Proximity",65,[0.8,0,0,0,0,0]),
 ("K15","Proximity",20,[0.6,0,0,0,0,0]),
]
# shared packages: built / integrated / obligations -> mapped to S1 / (S2,S3,S6) / (S4,S5)
shared = [("Switch gadgets","Encoding",47,(1.0,0.5,0.15)),("Claim ledger + form recipe","Batch",51,(1.0,0.4,0.2))]
for n,l,h,(b,i,o) in shared: kinds.append((n,l,h,[b,i,i,o,o,i]))
W = {
 "equal":[1/6]*6,
 "effort":[.12,.18,.10,.30,.18,.12],
 "pace":[.056,.083,.139,.417,.25,.056],
}
tot=sum(k[2] for k in kinds); print("total hours",tot)
for wn,w in W.items():
    s=sum(k[2]*sum(a*b for a,b in zip(k[3],w)) for k in kinds)/tot
    print(wn, round(100*s,1))
    lanes={}
    for n,l,h,r in kinds:
        lanes.setdefault(l,[0,0]); lanes[l][0]+=h*sum(a*b for a,b in zip(r,w)); lanes[l][1]+=h
    print("  ",{l:round(100*a/b,1) for l,(a,b) in lanes.items()})
# equal weight per package instead of plan hours
for wn,w in W.items():
    s=sum(sum(a*b for a,b in zip(k[3],w)) for k in kinds)/len(kinds); print("eq-pkg",wn,round(100*s,1))
# per rung average (hours weighted)
print("rung avgs",[round(sum(k[2]*k[3][i] for k in kinds)/tot,3) for i in range(6)])
for n,l,h,r in kinds: print(f"{n:28s}{l:10s}{h:4d} ", " ".join(f"{x:4.2f}" for x in r), f" eq={100*sum(r)/6:5.1f} eff={100*sum(a*b for a,b in zip(r,W['effort'])):5.1f}")
# sensitivity: +/-0.1 on every non-S1 rung score (clipped)
for d in (-0.1,0.1):
    s=sum(k[2]*sum(min(1,max(0,a+(d if i>0 else 0)))*b for i,(a,b) in enumerate(zip(k[3],W['effort']))) for k in kinds)/tot
    print("sens",d,round(100*s,1))
# effort view
spent={"Encoding":9,"Lookup":4.75,"Layers":4.25,"Head":4.25,"Batch":4.25,"Proximity":5.75}
rem={"Encoding":(15,20,27),"Lookup":(13,17,22),"Layers":(10,13,17),"Head":(8,10,13),"Batch":(15,20,26),"Proximity":(17,22,28)}
S=sum(spent.values()); print("spent",S)
for i,nm in enumerate(("low","mid","high")):
    R=sum(v[i] for v in rem.values()); print(nm,R,round(100*S/(S+R),1), {l:round(100*spent[l]/(spent[l]+rem[l][i])) for l in spent})
