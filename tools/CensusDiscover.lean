import Johnson.Desc.Link.LinkWritten
import Johnson.G.DryKeyLit
import Johnson.G.DryProofLit
import FlashVerify.Census.Key
import Lean

/- Discovery only: compiled evaluation, never cited as a proof. -/
open Lean VerifiableInference.Desc
def srcJ : Fmt.Src → Json
  | .own n => Json.mkObj [("own", toJson n)]
  | .given root start => Json.mkObj
      [("given_root", toJson (root.data.toList.map UInt8.toNat)),
       ("given_start", toJson (start.data.toList.map UInt8.toNat))]

def shapeJ (s : Fmt.Shape) : Json := toJson (s.a, s.W, s.stored, s.tree)
def storedJ (s : Fmt.Stored) : Json := Json.mkObj
  [("shape", shapeJ s.sh), ("salt", toJson s.salt), ("item", toJson s.item),
   ("lo", toJson s.lo), ("count", toJson s.count)]
def entryJ (e : Fmt.Entry) : Json := toJson
  (e.name, [e.count,e.work,e.msg,e.roots,e.answers,e.drawE,e.drawNZ,e.poss,e.logN,e.trits,e.rows])
def roundJ (r : Fmt.DeclaredRound) : Json := Json.mkObj
  [("entry", entryJ r.entry), ("stored", toJson (r.stored.map storedJ)),
   ("open_refs", toJson (r.opens.map fun x => reprStr x.2)),
   ("opens", toJson (r.opens.map fun x => shapeJ x.1))]
def oracleJ (o : Oracle) : Json := Json.mkObj
  [("depth", toJson o.logLength), ("words", toJson o.words),
   ("tenants", toJson (o.tenants.map fun t => Json.mkObj
      [("main", toJson t.main), ("mask", toJson t.mask), ("degree", toJson t.degree),
       ("sampled", toJson t.sampled), ("groups", toJson t.groups)]))]
def blockJ {S C : Type} (b : Block S C) : Json := Json.mkObj
  [("name", toJson b.name), ("chain", toJson b.place.chain),
   ("link", toJson b.place.link), ("piece", toJson b.place.piece),
   ("kind", toJson (reprStr b.place.kind)), ("before", toJson b.before),
   ("claims", toJson (b.claims.map (·.1))), ("after", toJson (b.after.map (·.1))),
   ("oracles", toJson (b.oracles.map fun os => os.map oracleJ)),
   ("rounds", toJson (b.rounds.map roundJ))]

#eval IO.println ((toJson ((Desc.K15.linkProtocolChain Desc.K15.frP).blocksInOrder.map blockJ)).compress)

def dryOpensJ (arm : String) (chain : Nat) (rs : OnBytes.Params.Rounds) : List Json :=
  rs.zipIdx.filterMap fun (r, i) =>
    if r.1.opens.isEmpty && r.2.isEmpty then none else some (Json.mkObj
      [("arm", toJson arm), ("chain", toJson chain), ("round", toJson i),
       ("entry", entryJ r.1.entry), ("stored", toJson (r.2.map storedJ)),
       ("open_refs", toJson (r.1.opens.map fun x => srcJ x.2)),
       ("opens", toJson (r.1.opens.map fun x => shapeJ x.1))])

#eval IO.println ((toJson (
  dryOpensJ "proof" 1 Johnson.G.dryProofFull.1 ++
  dryOpensJ "proof" 2 Johnson.G.dryProofFull.2.1 ++
  dryOpensJ "proof" 3 Johnson.G.dryProofFull.2.2 ++
  dryOpensJ "key" 1 Johnson.G.dryKeyFull.1 ++
  dryOpensJ "key" 2 Johnson.G.dryKeyFull.2.1 ++
  dryOpensJ "key" 3 Johnson.G.dryKeyFull.2.2)).compress)

#eval IO.println ((toJson ((Desc.K14.blocksOr FlashVerify.Census.keyK14).map blockJ)).compress)
