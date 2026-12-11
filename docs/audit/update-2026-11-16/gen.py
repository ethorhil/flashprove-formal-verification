import re, importlib.util, io, contextlib
spec=importlib.util.spec_from_file_location("s","score2.py"); s=importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(s)
W=s.W['effort']
def pct(x): return int(round(100*x))
order=[("Encoding",["K1","K2","Switch parts"]),("Lookup and range",["K3","K8"]),("Layers",["K4","K5"]),("Head and reply",["K6","K7","K11"]),("Batch and close",["K9","K10","K13","Claim ledger"]),("Proximity and link",["K12","K14","K15"])]
names={"K1":"K1 send","K2":"K2 code switch","Switch parts":"Shared switch parts","K3":"K3 lookups","K8":"K8 range, door piece","K4":"K4 layer steps","K5":"K5 attention","K6":"K6 head","K7":"K7 reply","K11":"K11","K9":"K9 batch","K10":"K10 close","K13":"K13","Claim ledger":"Shared claim ledger","K12":"K12 proximity test","K14":"K14","K15":"K15"}
rows=[]
for lane,ks in order:
    rows.append(f'<tr class="lane"><td colspan="10">{lane}</td></tr>')
    for k in ks:
        o=s.old[k][2]; n=s.new[k][2]; h=s.old[k][1]
        to=100*sum(a*b for a,b in zip(o,W)); tn=100*sum(a*b for a,b in zip(n,W))
        oc="".join(f'<td class="h" style="--v:{x}">{pct(x)}</td>' for x in o)
        nc="".join(f'<td class="h{" chg" if pct(x)!=pct(y) else ""}" style="--v:{x}">{pct(x)}{("<i>▲</i>" if x>y else "<i>▼</i>") if pct(x)!=pct(y) else ""}</td>' for x,y in zip(n,o))
        d=round(tn)-round(to)
        rows.append(f'<tr class="o"><td rowspan="2" class="k">{names[k]}</td><td rowspan="2" class="n">{h}</td><td class="w">15 Nov</td>{oc}<td class="n">{round(to)}%</td></tr>')
        rows.append(f'<tr class="nw"><td class="w">16 Nov</td>{nc}<td class="n"><b>{round(tn)}%</b>{" <span class=d>"+("+" if d>0 else "")+str(d)+"</span>" if d else ""}</td></tr>')
open("ladder_rows.html","w").write("\n".join(rows))
print(len(rows),"rows")
