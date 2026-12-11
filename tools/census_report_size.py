#!/usr/bin/env python3
"""Combine discovery counts with explicit layout assumptions; not a circuit measurement."""
import collections,csv,datetime,json,math
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];WORK=ROOT.parent;OUT=ROOT/'evidence/census'

def main():
    steps=json.loads((ROOT/'evidence/census/inputs/proof-steps.json').read_text())
    for s in steps:s['arm']='proof'
    steps+=json.loads((OUT/'key-link-steps.json').read_text())
    fs=list(csv.DictReader((OUT/'transcript-cost.csv').open()))
    mk=list(csv.DictReader((OUT/'merkle-cost.csv').open()))
    def owner(a,c,r):
        matches=[s for s in steps if s['arm']==a and s['chain']==c and s['round_start_in_chain']<=r<s['round_end_exclusive']]
        assert len(matches)==1,(a,c,r)
        return matches[0]['kind']
    tallies=collections.defaultdict(collections.Counter)
    for s in steps:
        tallies[s['kind']]['steps']+=1;tallies[s['kind']]['rounds']+=s['rounds']
    for r in fs:
        k=owner(r['arm'],int(r['chain']),int(r['round']))
        tallies[k]['fs_calls']+=int(r['calls']);tallies[k]['fs_compressions']+=int(r['compressions'])
    for r in mk:
        k=owner(r['arm'],int(r['chain']),int(r['round']))
        tallies[k]['merkle_leaf_upper']+=int(r['leaf_compressions_upper'])
        tallies[k]['merkle_node_upper']+=int(r['node_compressions_upper'])
        tallies[k]['merkle_expected']+=float(r['expected_leaf_compressions'])+float(r['expected_node_compressions'])
    # Allocation-cell allowances; three cells/E3 operation. These are not measured
    # compiled K-kind rows. K8: bits + 1..5 E3 operations per trit.
    nonhash={1:(200000,2000000),2:(200000,2000000),3:(8000000,30000000),
      4:(5000000,20000000),5:(2000000,15000000),6:(500000,3000000),7:(100,1000),
      8:(110774016+3*55387008,110774016+15*55387008),9:(50000,500000),
      10:(100000,2000000),11:(100000,1000000),12:(10000000,200000000),
      13:(100000,1000000),14:(1000000,20000000),15:(500000,5000000),0:(10000,100000)}
    rows=[]
    for k in [f'K{i}' for i in range(1,16)]+['frame']:
        t=tallies[k];lo,hi=nonhash[0 if k=='frame' else int(k[1:])]
        c=t['fs_compressions']+t['merkle_leaf_upper']+t['merkle_node_upper']
        rows.append(dict(kind=k,**{key:t[key] for key in ['steps','rounds','fs_calls','fs_compressions','merkle_leaf_upper','merkle_node_upper']},
          hash_compressions_upper=c,hash_allocation_cells_upper=19893*c,
          nonhash_cells_low=lo,nonhash_cells_high=hi,
          proposed_arithmetic_columns=100,arithmetic_rows_low=math.ceil(lo/100),arithmetic_rows_high=math.ceil(hi/100)))
    with (OUT/'size-by-kind.csv').open('w') as f:
        w=csv.DictWriter(f,lineterminator='\n',fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    ftotal=sum(int(r['compressions']) for r in fs)
    expected=ftotal+sum(float(r['expected_leaf_compressions'])+float(r['expected_node_compressions']) for r in mk)
    upper=sum(r['hash_compressions_upper'] for r in rows)
    grid=sum(int(r['depth'])*(32+int(r['draws'])*(int(r['depth'])+194)+2*int(r['draws'])**2) for r in mk)
    totals=dict(fs_compressions=ftotal,hash_expected=expected,hash_upper=upper,
        grid_separate_trees_cells=grid,nonhash_low=sum(r['nonhash_cells_low'] for r in rows),
        nonhash_high=sum(r['nonhash_cells_high'] for r in rows),
        hash_padded_cells_expected=26400*expected,hash_padded_cells_upper=26400*upper,
        hash_prove_hours_expected=expected*.0245/3600,hash_prove_hours_upper=upper*.0245/3600,
        chunks_16384=[math.ceil(expected/16384),math.ceil(upper/16384)],
        chunks_4096=[math.ceil(expected/4096),math.ceil(upper/4096)],
        chunks_2048=[math.ceil(expected/2048),math.ceil(upper/2048)])
    (OUT/'size-estimate.json').write_text(json.dumps(totals,indent=2)+'\n')
    lines=['# Circuit size — estimate, not a measured full verifier','',datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S UTC'),'',
      '**Budget roughly 23–30 billion main cells with ordinary padding. One proof in today’s in-memory backend is not plausible.** Hashing alone suggests **53–62 chunks of 16,384 compressions**, before arithmetic and headroom. The measured hash memory at that size is 62 GB; use smaller chunks for smaller machines. At 4,096 compressions the hash-only count is 210–245 chunks (15.6 GB measured per chunk); at 2,048 it is 419–489 chunks. These counts do not authorize separate uncomposed proofs.',
      '', '## Counted written schedules and estimated hashing','',
      'Counts below are discovery data. The Fiat–Shamir count is Python arithmetic on written upstream rounds; Merkle shapes come from compiled Lean evaluation, then Python arithmetic. None is a proof that these constants describe an accepting full verifier.', '',
      '| Arm | Rounds | FS calls | FS compressions | Merkle leaf compressions, max slots | Merkle nodes, independent paths |',
      '|---|---:|---:|---:|---:|---:|']
    f=json.loads((OUT/'transcript-cost.json').read_text());m=json.loads((OUT/'merkle-cost.json').read_text())
    for a in ['proof','key','link']:
        v=f[a.title()];q=m[a]
        lines.append(f'| {a} | {v["rounds"]:,} | {v["calls"]:,} | {v["compressions"]:,} | {q["leaf_compressions_upper"]:,} | {q["node_compressions_upper"]:,} |')
    lines+=['',f'Total FS: **{ftotal:,}** compressions. Merkle: about **401,905 expected** or **546,655** without shared paths. Total: **{expected:,.0f}–{upper:,}**. The lower figure assumes uniform independent positions; it is an expectation, not a lower bound. The upper figure is a sizing envelope on these listed openings, not a proved ceiling on executableVerifier (front hashes and binding work are discussed below).',
      '', 'FS formula: `wordsAtMost = poss + 18*(drawE-drawNZ) + 36*drawNZ + ceil(trits/32) + sealWords`; calls = `ceil((firstBlock(work)+ceil(words/4))/2)`; compressions/call = `ceil((messageBytes+32)/128)`. The 32 bytes are the label and call tail. Salt/personalization are parameters. Each call hashes its full message; no common-prefix saving assumed. Current first-try draw policy still allocates full rows. A proved first-try row truncation would give 310,110 FS compressions; this saving is excluded.',
      '', 'Merkle: one compression per internal node. Each leaf uses `ceil((16+8*W+fillLen(W,salt)+salt)/128)` compressions, including FlashProve’s salt alignment. Stored leaves use their own salt; other leaves assume the pinned 40-byte salt. 132 listed tree openings, 19,654 maximum leaf slots. Positions deduplicate; independent paths overcount shared ancestors. Expected nodes at level h are `2^h*(1-(1-2^-h)^N)`. No reuse across files is assumed. This model does not hash all 2^32 leaves of the stored trees.',
      '', '## Per kind, all three files','',
      'Arithmetic ranges below are allocation-cell estimates, excluding hashing and forest routing. “Rows at 100 columns” is a layout equivalent, not an existing chip. Any implementation must retain its exact transcript/state/claim bindings. Hash work is attributed to the block where the round/opening occurs.', '',
      '| Kind | Steps | Rounds | FS compressions | Merkle compressions, path envelope | Arithmetic cells | Rows at 100 columns |',
      '|---|---:|---:|---:|---:|---:|---:|']
    for r in rows:
        lines.append(f'| {r["kind"]} | {r["steps"]} | {r["rounds"]:,} | {r["fs_compressions"]:,} | {r["merkle_leaf_upper"]+r["merkle_node_upper"]:,} | {r["nonhash_cells_low"]/1e6:.3g}–{r["nonhash_cells_high"]/1e6:.3g}M | {r["arithmetic_rows_low"]:,}–{r["arithmetic_rows_high"]:,} |')
    lines+=['', 'Assumptions behind arithmetic: E3 Mul/MAdd/Fold/Inv allocate three cells and three constraints. K3’s 62,531 rounds use roughly 30–150 cells each, plus about 25 shared 2^16 equality tables (~4.9M cells), dot/join and ledger work. K4/K5 allow 7–35M for layer/attention identities and rotary factors. Two `TokenClaim` instances cost 307,206 cells (153,603 each); one dense head term about 1,000 E3 products / 3k cells, with head margin and other operations allowed separately. K8’s 1,730,844 words cost exactly 110,774,016 bit-allocation cells at 64 per word; the estimate adds 1–5 E3 operations per one of 55,387,008 trits. This arithmetic range is not measured. Other ranges allow row evaluation, folding, state checks and claim ledgers; K12 remains particularly uncertain.',
      '', '## Width and height assumptions','',
      '| Component | Columns | Logical rows (before padding) |',
      '|---|---:|---:|',
      '| blake2b_f | 865 | 0.86–1.00M |',
      '| blake2b_g | 193 | 96 per compression: 82–96M |',
      '| xor64 | 25 | about 20 per compression: 17–20M |',
      '| vertex caller | 153 | about 294k expected internal nodes, at most 438,403 paths |',
      '| bytes / byte_xor | 1 each | 256 / 65,536 per ensemble |',
      '| K8 Trits32 core | 64 allocated bit cells, plus input/output wiring | 1,730,844 words |',
      '| arithmetic layout equivalent | 100 (assumed) | about 3–13M |',
      '| current forest level row | `32 + N*(a+194) + 2*N^2` | a rows per separate tree grid |',
      '', f'The hash allocation model is 865 + 96*193 + 20*25 = **19,893 cells/compression**, before vertex callers and tables. The earlier benchmark measured about 26,400 including padding. That gives **{26400*expected/1e9:.1f}–{26400*upper/1e9:.1f}B hash cells**. Add ~0.30–1.24B arithmetic cells, ordinary padding, routing and callers for the 23–30B total. These heterogeneous tables have no useful single total column count; their cell counts add.',
      '',f'Forest routing must not be silently treated as the proposed narrow design: the current `GridRow.LRowN` contains **two N² arrays**. At one grid per listed tree opening it costs about **{grid/1e6:.1f}M cells** before padding, with maximum width **143,477** at N=219. This layout is wide and repeats byte digests. One grid for all 19,654 slots would be far worse. Splitting the verifier forest into per-tree grids needs a composition proof, or implement/prove the sorted-neighbour layout (roughly 41–200 cells per slot/level). This is a recommendation for 4.1/4.3, not a new contract.',
      '', '## Time, memory and omissions','',
      f'At the existing 24.5 ms/compression benchmark, hash proving is **{expected*.0245/3600:.1f}–{upper*.0245/3600:.1f} hours**, plus witness generation (about 22% in that benchmark). Hash peak-memory extrapolation is roughly **3.2–3.8 TB**, using 3.8 GB per 1,024 compressions. Raw eight-byte main cells alone are about 180–240 GB; they are not a safe RSS estimate. No full circuit or new prover benchmark was run.',
      '', 'The current narrow padding implementation may double downstream table heights because padding rows pull new facts. The 23–30B estimate assumes this is fixed or avoided; otherwise allow about twice the hash-table footprint. The cost benchmark, not the 103-vertex timing, supplies the 24.5 ms factor.',
      '', 'Fixed public-table hash checks can be discharged by upstream public-file theorems; those theorem imports are not all in this cache. Variable commitments, seed0/seedJ, chain starts/configuration hashing, binding-tree work and front checks still need circuits and sizing. Reserve several percent for those hashes and state/wiring overhead; their exact counts are not included above. Likewise these are not constraints/LogUp/FRI cells or proof bytes. Backend memory multipliers already account for much of that in the quoted benchmark.',
      '', 'The old 794,273 figure is called **hash calls** in upstream `docs/limits.md:426`, but compressions in this repo’s earlier cost report. It is a C++ run count with lazy draws and sharing, not a kernel-proved count for this fixed-row circuit. Do not subtract it from the FS count to infer Merkle cost.',
      '', 'Recommendations: preserve all chain/state/claim and hash-chain boundaries in the composition theorem; budget hundreds of small hash chunks on small-server (30 GiB) memory; keep K8 word ranges and long BASE transcript messages splittable; measure K3 and K8 arithmetic and the forest layout in the pilot before fixing capacities. Splitting proofs requires proved binding/composition. A count of chunks alone supplies neither.',
      '', 'Reproduce: `tools/census_size.py`, compiled `tools/CensusDiscover.lean`, `tools/census_merkle.py`, `tools/census_key_link.py`, then `tools/census_report_size.py`. Data and formulas are in `evidence/census/`.']
    (OUT/'size-estimate.md').write_text('\n'.join(lines)+'\n')
    (WORK/'interim/1-size.md').write_text('\n'.join(lines)+'\n')
    print(json.dumps(totals,indent=2))
if __name__=='__main__':main()
