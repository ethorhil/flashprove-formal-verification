#!/usr/bin/env python3
"""Source census, with evaluated written openings. Not a proof of live-plan equality."""
import collections
import csv
import hashlib
import json
import re
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
WORK=ROOT.parent
UP=WORK/'upstream/FlashProve/lean'
OUT=ROOT/'evidence/census'
from census_literals import at_def,uncomment
from census_size import dry

LANES={**dict.fromkeys(['K1','K2'],'Encoding'),**dict.fromkeys(['K3','K8'],'Lookup and range'),
 **dict.fromkeys(['K4','K5'],'Layers'),**dict.fromkeys(['K6','K7','K11'],'Head and reply'),
 **dict.fromkeys(['K9','K10','K13'],'Batch and close'),**dict.fromkeys(['K12','K14','K15'],'Proximity and link')}

# Source-reviewed lenses. Names such as st denote the whole subtree; nested ledger
# writes inside helpers are not claimed to be independent circuit cells.
KEY1={
 1:('idx.1.send','Key.sendIndexMasks','d,owed','d,owed,sent,idx','K1 send plus save index-mask message number'),
 2:('msg.1.send','Key.sendOwnMessage','d,owed,idx','d,owed,sent,grp,rider','K1 send plus Wf admission and new/join ranges group'),
 4:('rng.0.rows','Key.layRows','base.rows,grp,d.st.groups','d','Require all lookup rows; add flattened rows to ranges group'),
 5:('ranges proximity','Key.rangesTest / enterRanges / leaveRanges','d,grp,rider,owed,base.keys,base.rows','d.st,d.book,d.roots,owed','Require no debt, all lookups, correct unstarted group rows; K12; require testEnded'),
 13:('batt.1.batt','Key.batchTableRows','base.keys,d,idx,pile,atEnd,owed,msgW,ids,lin','pile,atEnd,owed,msgW,ids,lin,d','layPile; K13.frontB; claimCombinationBlock; quietB'),
 14:('w.1.send','Key.sendW','msgW,d,owed,idx,pile,atEnd,ids,lin','d,owed,sent,ids,lin','Check announced message; K1 send; save IDs; K13.rowsB'),
 15:('seal','Key.firstChainEnd','owed,lin,d.st,d.book,d.roots,d.opened','none','Sealed chain end, no debt, all groups except own tested')}
LOOK={
 0:('laid','Key.lookupLink.lay','base.fork','none','Require no open fork'),
 1:('caller','Key.caller','base.fork,base.keys,d,idx','d,base.fork,base.heard,base.home','Take mask slots; make homes; require ordered lookup and complete homes'),
 2:('K3','K3.lookupKind Key.lookupSeat','base.fork','base.fork,base.heard','Require ledger/room/slot count; hearG; save hearing and fork'),
 3:('layer','Key.layer','base.fork,base.heard,base.home,base.rows,base.keys','base.fork,base.rows,base.keys','Run claimsInBy; rowsInOrder; keyClaims; pay owedJoin; doneG'),
 4:('behind the batching','Link.runBehind','none','none','orderAfter=[], tests=.ok (): trivial but an actual step'),
 5:('cleared','Key.lookupLink.clear','none','base.fork,base.heard,base.home','Clear fork/hearing/homes; retain rows and key claims')}
SHARED={
 0:('shared front','Key.sharedFront','none','none','Six public sharedFrontClauses; identity decide'),
 1:('LIN point','K14.linPoint','st','loc.psiSh,loc.gU,loc.gOmega,st','Draw psi_sh; open Gu/Gomega; gamma is derived from psi_sh; keep the pending pile across W sending'),
 2:('send o_u','K14.sendAt / behindU','st,book,roots,opened,loc','st,book,roots,opened,loc','K1; save u/group/mask locations'),
 3:('(rec_gamma)','K14.laysRec','loc,st','st','Add record rows on u; no transcript round'),
 4:('LOC','K14.loc','loc,st','st','Read stored table item 0; add loc_x rows on u'),
 5:('send o_omega','K14.sendAt / behindOmega','st,book,roots,opened,loc','st,book,roots,opened,loc','K1; Omega and split masks; save their locations'),
 6:('joins','K14.joins','loc,st,book','st','Check Omega alone in its tree; join messages to groups; no transcript round'),
 7:('LIN zeta','K14.linZeta','loc','loc','Save drawn zeta for the fold and pending dot'),
 8:('SPLIT','K14.split','loc,st','st','Read mu; consume split-mask entry; split fold constraint across Gu and Gomega'),
 9:('proximity Gu','K12.Seat.onGu','st,book,roots,loc','st,book,roots','K12 on Gu with first mask; record, locations and FoldU rows'),
 10:('proximity Gomega','K12.Seat.onGomega','st,book,roots,loc','st,book,roots','K12 on Gomega; FoldO and mask rows'),
 11:('end chain 2','K12.Seat.last','st','none','Shared end: seal and untestedL st; all groups started and sampled messages in tested groups')}
THIRD={
 0:('K14 second part','Third.batchLinearConstraintsSecondPart','st,book,roots,loc','st,book,roots,opened,loc.border,loc.omega','Take over shared Omega; lay Dot; clear border and opened; no transcript round'),
 1:('taken trees sources','Third.takenSources','st.groups,loc,book','none','Check equality of carried tree source sets; state unchanged'),
 2:('own proximity','K12.Seat.onOwn','st,book,roots,loc.own,loc.mask','st,book,roots','K12 own test on index masks, W and Omega'),
 3:('end chain 3','Third.end₃','st,book,roots,opened','none','Unsealed end; all groups and sampled messages tested')}
LINK={
 0:('K15.frontBlock','none','none','codes.lengthsOk && linkOk; identity decide'),
 1:('K15.point','st','st,loc.gamma,loc.g','Open group G; one gamma shared by both table folds'),
 2:('K15.sendK1 / K15.behind','st,book,roots,opened,loc','st,book,roots,opened,loc','K1 sends o0/o1; first mask and fold layouts recorded; joins happen at piece 3'),
 3:('K15.laysRec','loc,st','st','K14.recGamma at each key; add both rows to G'),
 4:('K15.link','loc,st','st','K14.locX at each table; split the 124 draws into 62+62'),
 5:('K15.phi','loc,st','st','eqPhi: tensorBelow at phi on [0,cut), o0 minus o1, target zero'),
 6:('K15.testBlock / K12.proximityTestKind','st,book,roots,loc.g,loc.firstMask','st,book,roots','36 rounds; guarded K12 on G'),
 7:('K15.linkProtocolChain / ChainEnd.chainEnd','st,book,roots,opened','none','Unsealed end; untestedL st')}

def csv_write(name,rows):
    keys=list(dict.fromkeys(k for r in rows for k in r))
    with (OUT/name).open('w') as f:
        w=csv.DictWriter(f,lineterminator='\n',fieldnames=keys);w.writeheader()
        w.writerows({k:json.dumps(v,ensure_ascii=False) if isinstance(v,(list,dict)) else v for k,v in r.items()} for r in rows)

def dump(name,x): (OUT/name).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')

def main():
    written=uncomment((UP/'Johnson/RunOne/Sound/KeyPlacesInScope.lean').read_text())
    chains=dry('Key')
    opens=json.loads((OUT/'openings-evaluated.json').read_text())
    steps=[]
    for c,nm in enumerate(['W₁','W₂','W₃'],1):
        off=0
        for ix,(pl,nr) in enumerate(at_def(written,nm).value()):
            ch,li,pc,kind=pl;assert ch==c
            info=(LOOK[pc] if li is not None else KEY1[pc]) if c==1 else (SHARED if c==2 else THIRD)[pc]
            name,builder,rd,wr,meaning=info
            before=[]
            if li is not None and pc==2: before=[[1,0],[1,1]]
            if c==1 and li is None: before={5:[[1,1]],13:[[1,0]]}.get(pc,[])
            if c==2: before={1:[[1,0],[1,5]],4:[[2,0]],7:[[2,0],[2,1],[2,2]],8:[[2,2]],9:[[2,0],[2,2]],10:[[2,1],[2,2]]}.get(pc,[])
            if c==3: before={2:[[1,0],[1,5],[2,1]]}.get(pc,[])
            entry_rows=[{'entry':e,'draw_kind':k} for e,k in chains[c-1][off:off+nr]]
            row=dict(id=f'key:c{c}:l{li if li is not None else "none"}:p{pc}',arm='key',chain=c,
                chain_index=ix,link=li,piece=pc,kind=kind,name=f'look{li}.{name}' if li is not None else name,
                variant=meaning,builder=builder,rounds=nr,round_start_in_chain=off,round_end_exclusive=off+nr,
                before=before,before_status='source-derived; messages not necessarily individual roots',
                state_reads=rd.split(','),state_writes=wr.split(','),
                claim_runs=['objects','planes','guests'] if kind=='K3' else [],after_checks=[],
                opened_reads=[r for r in opens if r['arm']=='key' and r['chain']==c and off<=r['round']<off+nr],
                fixed_parameters={'samples':1,'salt_bytes':40,'field':'Goldilocks E3','scope':'once',
                  'source':'Key.descriptionFromSource X N P at Lk6.AtPlan.keyFull',
                  'lookup':f'Wf.lookupsOf Lk6.AtPlan.keyX ⟨18,3076096⟩, index {li}' if li is not None else None},
                entry_runs=[{'count':len(list(g)),'entry':e,'draw_kind':k} for (e,k),g in __import__('itertools').groupby(entry_rows,key=lambda r:(r['entry'],r['draw_kind']))],
                status='source-counted at written full-size parameters; live key bridge not built')
            steps.append(row);off+=nr
        assert off==len(chains[c-1])
    link=json.loads((OUT/'link-evaluated.json').read_text())
    off=0
    for b in link:
        pc=b['piece'];builder,rd,wr,meaning=LINK[pc];nr=len(b['rounds'])
        steps.append(dict(id=f'link:c1:lnone:p{pc}',arm='link',chain=1,chain_index=pc,link=None,piece=pc,
            kind=b['kind'].split('.')[-1],name=b['name'],variant=meaning,builder=builder,rounds=nr,
            round_start_in_chain=off,round_end_exclusive=off+nr,before=b['before'],
            before_status='evaluated actual block; kernel tie in Census.Link',state_reads=rd.split(','),state_writes=wr.split(','),
            claim_runs=b['claims'],after_checks=b['after'],opened_reads=[r for r in b['rounds'] if r['opens'] or r['stored']],
            fixed_parameters={'source':'Desc.K15.frP','samples':1,'salt_bytes':40,'scope':'once','table_depth':32,'table_width':2048,
                'record_point_bits':29,'fold_point_bits':11,'columns':[62,62],'stage_k':[8,5,4,4,0]},
            entry_runs=b['rounds'],status='compiled evaluation of actual linkProtocolChain frP; selected projections kernel-tied'))
        off+=nr
    assert len(steps)==43 and off==41
    definitions=json.loads((OUT/'source-definitions.json').read_text())
    k14={b['piece']:b for b in json.loads((OUT/'key-k14-evaluated.json').read_text())}
    for s in steps:
        s['is_frame']=s['kind']=='frame'
        s['zero_round']=s['rounds']==0
        s['state_access_status']='source-reviewed subtree lenses; not a proved read/write effect system'
        if s['arm']=='key':
            s['fixed_parameters']['definitions']=[k for k,v in definitions.items()
                if v['name'] in ['keyOnceShape','csKey','keyRangesLines','keyX','keyRanges','keyFull']]
            if s['link'] is not None:
                s['fixed_parameters']['lookup_parameters_ref']=f'key-lookup-parameters.json[{s["link"]}]'
                s['fixed_parameters']['lookup_place']={'chain':1,'piece':2,'first':0,
                    'ns':'(faceOfLkp x).slots','samples':1,'scope':'once','bits':0,'guests':[]}
            if s['chain']==2 and s['piece'] in k14:
                b=k14[s['piece']]
                assert s['before']==b['before']
                assert s['rounds']==len(b['rounds'])
                s['sent_oracles']=b['oracles']
                s['sent_oracles_status']='compiled from keyK14 at upstream typed shape and keyCodes1'
                s['before_status']='kernel-tied at keyK14 typed parameters; live-file bridge separate'
            else:
                s['sent_oracles']=None
                s['sent_oracles_status']='not independently evaluated; entries give root/answer counts and openings give referenced shapes'
        else:
            s['sent_oracles']=link[s['piece']]['oracles']
            s['sent_oracles_status']='compiled from actual linkProtocolChain frP'
        if s['arm']=='link': paths=['Johnson/Desc/Link/LinkDesc.lean','Johnson/Desc/K15/K15.lean']
        elif s['chain']==2:paths=['Johnson/Desc/Key/Chains23.lean','Johnson/Desc/K14/Blocks.lean','Johnson/Desc/K14/Text.lean']
        elif s['chain']==3:paths=['Johnson/Desc/Third/Chain.lean','Johnson/Desc/Third/TakenSources.lean','Johnson/Desc/Third/K14BatchLinearConstraintsSecondPart.lean']
        elif s['link'] is not None:paths=['Johnson/Desc/Key/Link.lean','Johnson/Desc/First/Look/K3LookupGeneral.lean']
        else:paths=['Johnson/Desc/Key/One.lean','Johnson/Desc/Key/Chain1.lean']
        s['source_definition_refs']=[k for k,v in definitions.items() if v['path'] in paths]
    dump('key-link-steps.json',steps);csv_write('key-link-steps.csv',steps)
    claims=[]
    bodies={
      'objects':('g.rows.toList.map seat.claim; seat.mark s (F.paid g.owedObjects)',
        'messagesG/tieG/partsG/keysG construct Aff rows; mark owedObjects paid'),
      'planes':('planesG p.face g F []; mapM (seat.claimP s); pay g.owedPlanes',
        'Require unpaidG; three PlaneClaim values; update fork after planesG'),
      'guests':('mapM guest.form [] = some []; state unchanged','Named empty run, still in claim order')}
    for s in steps:
        for i,name in enumerate(s['claim_runs']):
            body,meaning=bodies[name]
            claims.append(dict(step_id=s['id'],run=name,order=i,body=body,meaning=meaning,
                source='Johnson/Desc/First/Look/K3LookupGeneral.lean:409',
                exact_body_ref='source-definitions.json::Johnson/Desc/First/Look/K3LookupGeneral.lean::lookupKind',
                seat_ref='source-definitions.json::Johnson/Desc/Key/Link.lean::lookupSeat',
                row_consumer_ref='source-definitions.json::Johnson/Desc/Key/Link.lean::layer',
                consumed_at=s['id'].replace(':p2',':p3'),after_run_test='Key.lookupLink.each = .ok ()'))
    dump('key-link-claims.json',claims);csv_write('key-link-claims.csv',claims)
    proof=json.loads((ROOT/'evidence/census/inputs/proof-steps.json').read_text())
    owners=[]
    for s in proof+steps:
        arm=s.get('arm','proof');k=s['kind']
        if k!='frame': lane=LANES[k];why='kind assignment in step4-plan 4.6'
        elif s['chain']>1 or arm=='link': lane='Proximity and link';why='shared/third/link chain frame'
        elif arm=='key' and s['link'] is not None: lane='Lookup and range';why='key lookup ledger frame'
        elif arm=='key' and s['piece']==4: lane='Lookup and range';why='lay ranges rows'
        elif s['link'] is not None:
            lane='Head and reply' if s['link']==24 else 'Layers';why='model-part link frame (K4/K5 or head); batch seam shared with Batch and close'
        else: lane='Batch and close';why='file front/end frame; integration owns enclosing runCore checks'
        owners.append(dict(id=s['id'],arm=arm,chain=s['chain'],chain_index=s['chain_index'],link=s['link'],piece=s['piece'],
            kind=k,rounds=s['rounds'],zero_round=s['rounds']==0,owner=lane,rationale=why))
    assert len(owners)==417 and len({x['id'] for x in owners})==417 and all(x['owner'] in LANES.values() for x in owners)
    dump('ownership.json',owners);csv_write('ownership.csv',owners)
    dump('run-tests.json',{
      'status':'source-reviewed control flow; full bodies in source-definitions.json',
      'all_steps':{'source':'Johnson/Desc/Block.lean::Block.step',
        'tests':['roundsFit, including nonzero draws as raw words',
          'groupsOf: sorted unique positions modulo each tree depth; stored parts first',
          'exact column keys, positions and widths; regroup then call decide with noDigest'],
        'chainAt':['nonempty block list','fold every block, including roundless blocks','no rounds or columns left over']},
      'key':{
        'slot_gates':['planWord is none','wantedOk','owedOk','data extraction','lawsAsk at planner answer'],
        'runCore_start':['planWord is none','okStart = instanceOk (including keyWordsBelow) && K14.okKey',
          'all three views have words below the prime','chain1 from chainStart codes {}',
          'chain2 from K14.first codes instance.key'],
        'views':'withEmptySealRound only on first view; chain2 already includes its seal; chain3 unsealed',
        'chain3_start':['firstOf chain1 end','require named W/own group/mask in lin',
          'require K14.ended chain2 end','Third.start3E carries shared end and first-chain record'],
        'fin':'Key.firstEndOk one chain1End && Third.fin3 chain3End',
        'claims':'two lookup links, each objects/planes/guests at hear index 1, consumed by layer; each/test callbacks trivial; no named after-checks',
        'seams':['first chain seal checks no owed rows and untestedButOwn',
          'shared seal checks untestedL','third takenSources checks source equality without mutation',
          'third end unsealed; untestedL'],
        'source_refs':['Johnson/Desc/Key/Slot.lean::keyDataAndDecisionOfDescription',
          'Johnson/Desc/Key/Desc.lean::descriptionFromSource','Johnson/Desc/Block.lean::runCore'],
        'caution':'fixedConfigurationDigest is for laying descriptions, never a substitute for actual transcript configuration hashing'},
      'link':{
        'runner':'OneChainFileDescription.runEnd (not three-chain runCore)',
        'start':['planWord: planOkCore && storedOk', 'okKey 0 first key && okKey 1 second key',
          'viewWordsBelowPrime','first P.codes at the key pair'],
        'view':'original view, no restored seal and no idle chains',
        'end':['chainAt consumes all rounds and columns','end block: unsealed ChainEnd with untestedL','fin = true'],
        'front':'codes.lengthsOk && linkOk codes shape samples',
        'claims':[], 'after':[],
        'source_refs':['Johnson/Desc/Link/LinkDesc.lean::linkDescriptionAt',
          'Johnson/Desc/Link/OneChainFileDescription.lean::OneChainFileDescription.runEnd']}})
    dump('summary.json',{a:{'steps':len(ss),'rounds':sum(x['rounds'] for x in ss),
          'zero_round_steps':sum(x['rounds']==0 for x in ss),'claim_sites':sum(len(x['claim_runs']) for x in ss),
          'after_sites':sum(len(x['after_checks']) for x in ss)}
        for a in ['key','link'] for ss in [[x for x in steps if x['arm']==a]]})
    print((OUT/'summary.json').read_text())

if __name__=='__main__':main()
