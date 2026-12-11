# Step-4.6 audit: baseline (main e9b3b19c, 14 Nov 23:21) vs update (main 6865ab4c, 16 Nov 02:58).
# rung order: S1 spec proofs, S2 piece built, S3 coverage, S4 assumptions, S5 join, S6 export+run
old = {
 "K1":("Encoding",52,[1.0,0.75,0.15,0.12,0.0,0.9]),
 "K2":("Encoding",61,[1.0,0.6,0.3,0.12,0.0,0.47]),
 "Switch parts":("Encoding",47,[1.0,0.5,0.5,0.15,0.15,0.5]),
 "K3":("Lookup",86,[0.7,0.4,0.15,0.17,0.2,0.37]),
 "K8":("Lookup",70,[0.8,0.05,0.0,0.08,0.0,0.0]),
 "K4":("Layers",34,[0.5,0.6,0.2,0.21,0.05,0.5]),
 "K5":("Layers",66,[0.6,0.65,0.9,0.16,0.05,0.45]),
 "K6":("Head",27,[0.9,0.6,1.0,0.24,0.0,0.0]),
 "K7":("Head",4,[1.0,0.9,1.0,0.25,0.0,1.0]),
 "K11":("Head",16,[1.0,0.6,1.0,0.33,0.0,0.0]),
 "K9":("Batch",24,[0.9,0.15,0.0,0.05,0.0,0.0]),
 "K10":("Batch",25,[0.85,0.5,0.8,0.09,0.25,0.0]),
 "K13":("Batch",44,[0.9,0.4,0.2,0.1,0.0,0.1]),
 "Claim ledger":("Batch",51,[1.0,0.4,0.4,0.2,0.2,0.4]),
 "K12":("Proximity",102,[0.9,0.25,0.11,0.14,0.1,0.0]),
 "K14":("Proximity",65,[0.8,0,0,0,0,0]),
 "K15":("Proximity",20,[0.6,0,0,0,0,0]),
}
new = {k:(v[0],v[1],list(v[2])) for k,v in old.items()}
def setk(k,r): new[k]=(new[k][0],new[k][1],r)
setk("K1",[1.0,0.75,0.15,0.11,0.0,0.9])      # one new open row (K1 sends below prime?)
setk("K2",[1.0,0.63,0.3,0.12,0.0,0.47])      # below-prime check now in the close circuit; +7 rows offset the credit
setk("K3",[0.72,0.47,0.15,0.18,0.2,0.37])    # lay kind kind3F, lloc, draw rows; arithmetic still outside
setk("K5",[0.8,0.68,0.9,0.27,0.4,0.45])      # chunk tied to chain step; dutyK5 on main, premises open
setk("K6",[0.9,0.63,1.0,0.2,0.0,0.0])        # wired6C; +5 new rows
setk("K11",[1.0,0.75,1.0,0.37,0.0,0.35])     # ensemble built, export theorem; no run
setk("K9",[0.9,0.15,0.0,0.10,0.1,0.0])       # shut duty (1 of 3 sub-blocks) over assumed circuit
setk("K10",[0.85,0.45,0.8,0.18,0.3,0.0])     # close duty on main over assumed circuit; CC ruled; old chunk off-route
setk("K12",[0.9,0.32,0.11,0.21,0.16,0.0])    # chunk + duty landed on main; rows/closure still parameters
W = {"equal":[1/6]*6,"effort":[.12,.18,.10,.30,.18,.12],"pace":[.056,.083,.139,.417,.25,.056]}
tot=sum(v[1] for v in old.values())
def total(d,w): return 100*sum(v[1]*sum(a*b for a,b in zip(v[2],w)) for v in d.values())/tot
def lanes(d,w):
    L={}
    for k,(l,h,r) in d.items():
        L.setdefault(l,[0,0]); L[l][0]+=h*sum(a*b for a,b in zip(r,w)); L[l][1]+=h
    return {l:100*a/b for l,(a,b) in L.items()}
for wn,w in W.items(): print(f"{wn:7s} old {total(old,w):5.1f}  new {total(new,w):5.1f}  delta {total(new,w)-total(old,w):+.1f}")
lo,ln=lanes(old,W['effort']),lanes(new,W['effort'])
print("lane ladder(effort):"); [print(f"  {l:10s} {lo[l]:5.1f} -> {ln[l]:5.1f} ({ln[l]-lo[l]:+.1f})") for l in lo]
ra=lambda d:[100*sum(v[1]*v[2][i] for v in d.values())/tot for i in range(6)]
print("rung avgs old",[round(x,1) for x in ra(old)]); print("rung avgs new",[round(x,1) for x in ra(new)])
print("per kind (effort-weighted row total):")
for k in old:
    o=100*sum(a*b for a,b in zip(old[k][2],W['effort'])); n=100*sum(a*b for a,b in zip(new[k][2],W['effort']))
    print(f"  {k:13s} {o:5.1f} -> {n:5.1f} ({n-o:+.1f})   old {[int(round(100*x)) for x in old[k][2]]} new {[int(round(100*x)) for x in new[k][2]]}")
spent_o={"Encoding":9,"Lookup":4.75,"Layers":4.25,"Head":4.25,"Batch":4.25,"Proximity":5.75}
spent_n={"Encoding":10,"Lookup":6.25,"Layers":5.25,"Head":5.25,"Batch":4.85,"Proximity":6.55}
rem_o={"Encoding":(15,20,27),"Lookup":(13,17,22),"Layers":(10,13,17),"Head":(8,10,13),"Batch":(15,20,26),"Proximity":(17,22,28)}
rem_n={"Encoding":(16,21.5,29),"Lookup":(12,16,21),"Layers":(9,12,16),"Head":(7,9,12),"Batch":(14,18,24),"Proximity":(16,21,27)}
def ev(sp,rm,i): S=sum(sp.values()); R=sum(v[i] for v in rm.values()); return S,R,100*S/(S+R)
for nm,sp,rm in (("old",spent_o,rem_o),("new",spent_n,rem_n)):
    print(nm,"effort view:",[tuple(round(x,1) for x in ev(sp,rm,i)) for i in range(3)], {l:round(100*sp[l]/(sp[l]+rm[l][1]),1) for l in sp})
eo={l:100*spent_o[l]/(spent_o[l]+rem_o[l][1]) for l in spent_o}; en={l:100*spent_n[l]/(spent_n[l]+rem_n[l][1]) for l in spent_n}
print("lane headline (midpoint):"); 
hw={"Encoding":160,"Lookup":156,"Layers":100,"Head":47,"Batch":144,"Proximity":187}
ho={l:(lo[l]+eo[l])/2 for l in lo}; hn={l:(ln[l]+en[l])/2 for l in ln}
[print(f"  {l:10s} {ho[l]:5.1f} -> {hn[l]:5.1f} ({hn[l]-ho[l]:+.1f})") for l in lo]
print("overall midpoint old",round((total(old,W['effort'])+ev(spent_o,rem_o,1)[2])/2,1),"new",round((total(new,W['effort'])+ev(spent_n,rem_n,1)[2])/2,1))
print("weighted lane old",round(sum(hw[l]*ho[l] for l in hw)/794,1),"new",round(sum(hw[l]*hn[l] for l in hw)/794,1))
