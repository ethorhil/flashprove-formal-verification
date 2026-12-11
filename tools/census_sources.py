#!/usr/bin/env python3
"""Attach exact source definitions to the human-reviewed key/link census.

These are source excerpts, not evaluated functions or proofs. Definition names
are relative to the namespace in the named source file.
"""
import hashlib
import json
import re
from pathlib import Path
from census_literals import Literal, uncomment

ROOT = Path(__file__).resolve().parents[1]
UP = ROOT.parent / 'upstream/FlashProve/lean'
OUT = ROOT / 'evidence/census'
SOURCES = {
 'Johnson/Desc/Block.lean': ['groupsOf', 'Block.step', 'claimsInStep', 'Link.blocksInOrder', 'chainAt', 'runCore'],
 'Johnson/Desc/Key/Link.lean': ['lookupPlace', 'lookupSeat', 'caller', 'layerOrder', 'rowsInOrder', 'layer', 'lookupLink', 'layRows'],
 'Johnson/Desc/First/Look/K3LookupGeneral.lean': ['lookupKind', 'hearG', 'planesG'],
 'Johnson/Desc/Key/Chain1.lean': ['enterRanges', 'leaveRanges', 'firstEndOk', 'firstChain'],
 'Johnson/Desc/Key/One.lean': ['sendIndexMasks', 'sendOwnMessage', 'batchTableRows', 'sendW', 'firstChainEnd'],
 'Johnson/Desc/Key/Chains23.lean': ['sharedFrontClauses', 'sharedChain', 'thirdChain', 'beforeSharedPoint'],
 'Johnson/Desc/Key/Desc.lean': ['descriptionFromSource'],
 'Johnson/Desc/Key/Slot.lean': ['keyDataAndDecisionOfDescription'],
 'Johnson/Desc/Key/FileOk.lean': ['fileClauses', 'shapeClauses', 'planClauses'],
 'Johnson/Desc/K14/Blocks.lean': ['blocks', 'sendAt', 'oraclesOf'],
 'Johnson/Desc/K14/Text.lean': ['linPoint', 'laysRec', 'loc', 'joins', 'linZeta', 'split'],
 'Johnson/Desc/Third/TakenSources.lean': ['takenSources'],
 'Johnson/Desc/Third/Chain.lean': ['lastChainWithOwnTest'],
 'Johnson/Desc/Third/K14BatchLinearConstraintsSecondPart.lean': ['batchLinearConstraintsSecondPart'],
 'Johnson/Desc/Link/LinkDesc.lean': ['frontBlock', 'enter', 'leave', 'testBlock', 'linkProtocolChain', 'linkDescriptionAt'],
 'Johnson/Desc/Link/OneChainFileDescription.lean': ['OneChainFileDescription.planOk', 'OneChainFileDescription.runEnd'],
 'Johnson/Desc/K15/K15.lean': ['point', 'laysRec', 'link', 'phi'],
 'OnBytes/Params/KeyRec/OnceDefs.lean': ['keyOnceShape', 'keyCodes1'],
 'Johnson/Top/H/KeyRangesFull.lean': ['lk0Full', 'lk1Full'],
 'Johnson/Top/H/KeyRows.lean': ['csKey', 'shIdx', 'shMul'],
 'Johnson/Goal/PlanValues/KeySizesAtPlan.lean': ['keyRangesLines'],
 'Johnson/Goal/PlanValues/KeySizedReturns.lean': ['keyX', 'keyRanges', 'keyFull'],
}

def main():
    defs = {}
    unresolved = []
    for path, names in SOURCES.items():
        raw = (UP/path).read_text()
        clean = uncomment(raw)
        for name in names:
            pat = r'^(?:private |protected |noncomputable )*(?:def|abbrev) ' + re.escape(name) + r'(?=\s|\{)'
            m = re.search(pat, clean, re.M)
            if not m:
                unresolved.append((path, name))
                continue
            nxt = re.search(r'^(?:private |protected |noncomputable )*(?:def |abbrev |theorem |structure |inductive |end\b|namespace\b)', clean[m.end():], re.M)
            end = m.end() + nxt.start() if nxt else len(clean)
            body = clean[m.start():end].rstrip()
            defs[path+'::'+name] = {
                'path':path, 'name':name, 'line':raw.count('\n',0,m.start())+1,
                'source_sha256':hashlib.sha256(raw.encode()).hexdigest(),
                'body_without_comments':body,
                'status':'source text; no evaluation or proof claimed'}
    (OUT/'source-definitions.json').write_text(json.dumps(defs, indent=2, ensure_ascii=False)+'\n')
    raw = uncomment((UP/'Johnson/Top/H/KeyRangesFull.lean').read_text())
    lookups=[]
    for name in ['lk0Full','lk1Full']:
        body=defs['Johnson/Top/H/KeyRangesFull.lean::'+name]['body_without_comments']
        row={'definition':name}
        for field in ['d','mu','live','digitWeight','offset','paddingKey','parts','firstBound']:
            m=re.search(r'\b'+field+r'\s*:=',body)
            row[field]=Literal(body,m.end()).value()
        lookups.append(row)
    (OUT/'key-lookup-parameters.json').write_text(json.dumps(lookups,indent=2)+'\n')
    print(json.dumps({'definitions':len(defs),'unresolved_names':unresolved}))
    if unresolved: raise SystemExit(1)

if __name__=='__main__':main()
