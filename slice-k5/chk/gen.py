# Concatenate unbuilt lane modules into one scratch file for `lake env lean` (lean-pitfalls: checking
# a file that imports another new, unbuilt file). Usage: python3 -I slice-k5/chk/gen.py > slice-k5/chk/All.lean
L = 'FlashVerify/Lane/Layers/'
files = ['K5Chain.lean']
imps, bodies = [], []
for f in files:
    s = open(L + f).read().splitlines()
    imps += [l for l in s if l.startswith('import ')]
    bodies.append('\n'.join(l for l in s if not l.startswith('import ')))
imps = [i for i in dict.fromkeys(imps) if 'FlashVerify.Lane.Layers' not in i]
names = [ 'script_ownC_slots', 'rounds_ownC_length',
         'planS_length', 'planS_lt', 'rounds_entries', 'plan_msg', 'plan_drawE', 'plan_kind']
print('\n'.join(imps))
print('\n'.join(bodies))
for n in names:
    print(f'#print axioms FlashVerify.Lane.Layers.K5.{n}')
