shapes=[(42,'join',5),(9,'elems',5),(6,'elems',9),(120,'nothing',0),(24,'join',5),(54,'join',5),(0,'elems',5),(9,'join',5),(3,'join',5),(0,'elems',135),(60,'elems',5),(6,'elems',5),(36,'elems',5),(33,'elems',5),(33,'elems',9),(612,'nothing',0)]
plan="abbbbbbbbbbbbbbbbbcdebbbbbbbbbbbbbbcdfbbbbbbbbbbbbbcdghbbbbbbbbbbbbbbbbcdibbbbbbbbbbbbbcdjkibbbbbbbbbbbbbbbbbbbbcdgillllllllllmmmnnnnnnnnnnopgibbbbbbbbbbbbbbbbbcd"
from collections import Counter
c=Counter(plan); G=12
def p2(x):
  r=1
  while r<x: r*=2
  return r
def drawE(K): return 0 if K==0 else (30 if K==135 else 1)
# row cells: en,k (2) + x (9) + 3 inverses + msg 2n + nonce 2 + next 8 + drawn 3*drawE + z (rc+1 inverse) 1
def w(s): n,kd,K=s; return 2+9+3+2*n+2+8+3*drawE(K)+1
tot=0; pad=0; mx=max(w(s) for s in shapes)
print("shape n K count/group width rows(12g) padded")
for j,s in enumerate(shapes):
  ch=chr(97+j); k=c[ch]*G
  tot+=k*w(s); pad+=p2(k)*w(s)
  print(ch,s[0],s[2],c[ch],w(s),k,p2(k))
R=len(plan)*G
print("rounds",len(plan),"x12 =",R)
print("per-shape tables: cells",tot,"padded",pad)
print("union table: width",mx,"rows",p2(R),"cells",p2(R)*mx)
print("plan table rows",p2(R),"lookups",R)
