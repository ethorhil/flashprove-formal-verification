# Concatenate the K5 PSC-round kind's modules into one scratch file (they import each other and are
# not built). Usage: python3 -I slice-k5/chk/genrun.py > slice-k5/chk/Run.lean
L = 'FlashVerify/Lane/Layers/'
files = ['K5RunSeq.lean', 'K5RunStep.lean', 'K5RunEnsemble.lean', 'K5RunExport.lean']
imps, bodies = [], []
for f in files:
    s = open(L + f).read().splitlines()
    imps += [l for l in s if l.startswith('import ')]
    bodies.append('\n'.join(l for l in s if not l.startswith('import ')))
imps = [i for i in dict.fromkeys(imps) if 'FlashVerify.Lane.Layers' not in i]
names = ['k5Cut_size', 'runFrom_claim', 'ElemW.soundness', 'ElemW.completeness', 'eval_t3', 'eval_shiftZ',
         'Rnd3.soundness', 'Rnd3.completeness', 'toE_momP', 'claim_eq', 'segment_of_spec', 'stepSoundness',
         'stepCompleteness', 'step_ok', 'step_guar', 'stepN', 'gChans', 'rowR_guar', 'fresh',
         'ensemble_soundness', 'Export.exported_soundness']
print('\n'.join(imps))
print('\n'.join(bodies))
for n in names:
    print(f'#print axioms FlashVerify.Lane.Layers.K5C.{n}')
