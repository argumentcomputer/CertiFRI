import Cryptix.CertiAkita.PairedPublic
import Cryptix.CertiAkita.AirWorkProver
import Cryptix.CertiAkita.OuterV2Incremental

/-!
# CPU generator for the public APQ2 test vector

Only the public multiplication fixture is generated here. The GKR
message table and AIR sum-check messages are the existing reference
implementations. Nonce searches include the statement prefix in the
cached BLAKE2b input. Final replay uses the uncached public verifier.
-/

namespace CryptixTest.CertiAkita.PairedPublic

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.Fp128
open Cryptix.CertiAkita.OuterGkr Cryptix.CertiAkita.OuterLogUp
open Cryptix.CertiBlake2b

def fixture : Paired.Public.Statement := ⟨Example.context.anchor,Example.commitment⟩

def context (claim : Digest64) : Context := {Example.context with anchor := claim}

private def tries : Nat := 2^22

/-- Only the nested sum-check keys have bytes after the nonce. -/
private def search (k : OuterAir.Key 9) (post : Nat := 0) : WorkSearch.Result :=
  let bs := Paired.Public.input fixture (Work.domain k) k.input
  let i := bs.size - post - 4
  let saved := HashPrefix.prepare Paired.Public.freshDomain (bs.extract 0 i)
  let tail := bs.extract (i+4) bs.size
  WorkSearch.search tries fun nonce =>
    Work.filter k (HashPrefix.resume saved (nonce.val ++ tail))

private def next {stage : OuterRound.Stage} {n : Nat}
    (key : OuterRound.Key stage n → OuterAir.Key 9) (anchor : Digest64)
    (prev : OuterRound.Result) (m : OuterRound.Message) :
    Option (ByteArray × OuterRound.Result × Ext) := do
  let body := Ext.encodeList (m.constant :: m.higher)
  if h : body.size + 4 = stage.size ∧ prev.point.length ≤ n then
    let k := key ⟨anchor,prev.link,prev.value,body ++ V2.zeroNonce.val,prev.point,
      by rw [ByteArray.size_append,V2.zeroNonce.property,h.1],h.2⟩
    let (nonce,d,x) ← search k (prev.point.length * 32)
    return (body ++ nonce.val,⟨d,prev.point ++ [x],m.next prev.value x⟩,x)
  else none

private def layer : V2.Prover.EmitLayer := fun anchor fan n remain _ s table => do
  if h : n < 256 ∧ remain < 256 ∧ s.point.length = n then
    let l : V2.Layer := ⟨fan,n,remain,anchor,s.point,h.1,h.2.1,h.2.2⟩
    let (mc,link,lam) ← search (.tree (.mc l s.link s.node V2.zeroNonce))
    let mut proof := mc.val
    let mut out : OuterRound.Result := ⟨link,[],mix lam s.node⟩
    let mut values := table
    for _ in [0:n] do
      let m := V2.Cache.message l lam values out.point
      let (bs,r,x) ← next (fun k => .tree (.sc l lam k)) link out m
      proof := proof ++ bs
      out := r
      values := V2.Cache.shrink fan values x
    if len : out.point.length = n then
      let c := fastChildren fan out.point (lookup table)
      let l' := l.atPoint out.point len
      let (lo,d,x) ← search (.tree (.lo l' out.link out.value c V2.zeroNonce))
      let packet := proof ++ c.encode ++ lo.val
      match c with
      | .two a b => return (packet,⟨d,x :: out.point,foldPair x a b⟩)
      | .four a b u v =>
        let (hi,d',y) ← search (.tree (.hi l' d c V2.zeroNonce))
        return (packet ++ hi.val,⟨d',x :: y :: out.point,foldQuad x y a b u v⟩)
    else none
  else none

private def prefix? (trace : Trace) : Option (ByteArray × Request) := do
  let ctx := context fixture.claim
  let fixed := bindTrace 9 ctx fixture.cm
  let (tree,s) ← V2.Prover.generateBy layer fixed 14 tries (groups 9 trace)
  if hl : s.point.length = 14 then
    let h : Head 9 := ⟨fixed.anchor,s,hl⟩
    let mut ys : List Ext := []
    let mut d := s.link
    let mut ns := ByteArray.empty
    for _ in [0:9] do
      if bound : ys.length ≤ 9 then
        let (nonce,d',x) ← search (.draw h d ys bound V2.zeroNonce)
        ns := ns ++ nonce.val
        d := d'
        ys := ys ++ [x]
      else return ← none
    if len : ys.length = 9 then
      let (mixNonce,link,lam) ← search (.draw h d ys (Nat.le_of_eq len) V2.zeroNonce)
      let mut out : OuterRound.Result := ⟨link,[],mix lam s.node⟩
      let mut proof := ByteArray.empty
      let message := OuterAir.Prover.message fixed h ys lam trace
      for _ in [0:9] do
        let (bs,r,_) ← next (OuterAir.Key.sc h ys len lam) link out (message out.point out.value)
        proof := proof ++ bs
        out := r
      if size : out.point.length = 9 then
        let targets := (List.range 32).map (row out.point trace)
        have width : targets.length = 32 := by simp [targets]
        let (nonce,_,_) ← search (.batch h out.link out.point size targets width V2.zeroNonce)
        let packet : OuterAir.Packet := ⟨tree,ns ++ mixNonce.val,proof,targets,width,nonce⟩
        let r ← OuterAir.requestWith (n := 9) (fun k => Work.filter k (Paired.Public.raw fixture k))
          ctx fixture.cm packet.encode
        return (packet.encode,r)
      else none
    else none
  else none

private def workNonce (x : Paired.Statement) : Option V2.Nonce := Id.run do
  let pre := Paired.Public.input fixture Paired.personal (Paired.lane x 16)
  let state := HashPrefix.prepare Paired.Public.freshDomain pre
  for j in [0:tries] do
    let n : V2.Nonce := ⟨le 4 j,le_size 4 j⟩
    if Paired.work (HashPrefix.resume state n.val) then return some n
  return none

def generate (_ : Unit) : Option ByteArray := do
  let s ← Fp128.setup? seed
  let g := grid Example.rows
  if Fp128.commit s g != fixture.cm then return ← none
  let (pre,r) ← prefix? (asTrace g)
  let p ← QuadraticRoot.Point.ofCoords? r.point
  let es := QuadraticRoot.partials g p
  let m := QuadraticRoot.message s (QuadraticRoot.digits es)
  let x : Paired.Statement := ⟨fixture.cm,r.link,p,r.value,m,es⟩
  let nonce ← workNonce x
  let h := Paired.answers (Paired.Public.fold fixture) (x,nonce)
  let inner := Paired.encode ⟨nonce,pre,Paired.matching x h s g,
    QuadraticResponse.response g (Paired.right h)⟩
  let bs := Paired.Public.encode fixture inner
  if Paired.Public.verify s context bs then some bs else none

end CryptixTest.CertiAkita.PairedPublic
