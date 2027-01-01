import CryptixProofs.CertiAkita.QuadHeaderData
import CryptixProofs.CertiAkita.LinkHeaderRead

/-!
# Reconstruction before and after the post-report row

The seed and binding inputs contain all bytes inspected by the
report and moment readers. The last four bytes of the binding
are hashed, but are outside every report and moment window.
Reconstruction before the row uses no binding digest or field draws.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadHeader

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open Cryptix.CertiFRI
open LinkDigest (Seed toDigest)
open LinkPath (Hash)
open LinkWire (reportCount componentCount momentCount)
open QuadPath (channel parent postView)
open QuadWire (Header first)


def header (a : Seed) (b : QuadPath.Bind) : ByteArray :=
  Fp128.le 4 a.nonce.val ++ b.reports

def erase (t : Header) : Header :=
  {t with state := t.seed, r := 0, s := 0, w := 0}

def before? (nv : ℕ) (a : Seed) (b : QuadPath.Bind) (gold : Gold) : Option Header := do
  let bytes := header a b
  let seed := toP3Digest b.seed
  let mixer ← (List.range componentCount).mapM (gold seed)
  let reports ← (List.range reportCount).mapM (LinkWire.report? bytes)
  let moments ← (List.range (componentCount*momentCount)).mapM (LinkWire.moment? bytes)
  return ⟨nv,a.nonce.val,seed,mixer.toArray,reports.toArray,moments.toArray,seed,0,0,0⟩

def parse? (nv : ℕ) (a : Seed) (b : QuadPath.Bind) (d : Digest64)
    (gold : Gold) (row : Fin 3 → Digest64) : Option Header := do
  let pre ← before? nv a b gold
  let (r,s,w) ← QuadDraw.post? row
  return {pre with state := toP3Digest d,r,s,w}

theorem header_size (a : Seed) (b : QuadPath.Bind) : (header a b).size = first := by
  rw [header,ByteArray.size_append,Fp128.le_size,b.size]
  rfl

theorem header_agrees (a : Seed) (b : QuadPath.Bind) (wire : ByteArray)
    (bound : b.reports = wire.extract 4 first) : LinkHeader.Agrees (header a b) wire := by
  intro i lo hi
  have endReports : LinkWire.roundsStart = 17908 := rfl
  have endBind : first = 17912 := rfl
  have live : i < (header a b).size := by rw [header_size]; omega
  have length := b.size
  rw [bound,ByteArray.size_extract] at length
  have inside : i < wire.size := by omega
  have left : (Fp128.le 4 a.nonce.val).size ≤ i := by rw [Fp128.le_size]; exact lo
  rw [header,bound] at live ⊢
  rw [getElem?_pos (Fp128.le 4 a.nonce.val ++ wire.extract 4 first) i live,
    getElem?_pos wire i inside,ByteArray.getElem_append_right left,ByteArray.getElem_extract]
  simp only [Fp128.le_size,Nat.add_sub_of_le lo]

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64} {t : Header}

attribute [local irreducible] LinkWire.report? LinkWire.moment? List.mapM QuadDraw.post?
  QuadPath.channel header

theorem before_parsed (h : Receipt H nv ctx root air wire t) :
    before? nv h.startKey h.bindKey (channel H).gold = some (erase t) := by
  have same := header_agrees h.startKey h.bindKey wire rfl
  have nonce : h.startKey.nonce.val = t.nonce := rfl
  have seed : toP3Digest h.bindKey.seed = t.seed := toP3Digest_ofP3Digest _
  simp only [before?,seed,same.reports,same.moments,h.gold,h.reports,h.moments,
    Option.bind_eq_bind,Option.bind_some,Array.toArray_toList,Option.pure_def,nonce,
    erase,h.nv_eq]

theorem before_fixed (h : Receipt H nv ctx root air wire t) :
    before? nv h.startKey h.bindKey
      (channel (LinkCoin.fill QuadPath.postPlace (QuadPath.postPrior H))).gold = some (erase t) := by
  rw [QuadPath.post_gold_fixed]
  exact before_parsed h

theorem parsed (h : Receipt H nv ctx root air wire t) :
    parse? nv h.startKey h.bindKey (toDigest t.state) (channel H).gold
      (postView H (toDigest t.state)) = some t := by
  simp only [parse?,before_parsed h,h.post,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,erase,toDigest,toP3Digest_ofP3Digest]

end Cryptix.CertiAkita.QuadHeader
