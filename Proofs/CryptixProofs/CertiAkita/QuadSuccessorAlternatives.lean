import CryptixProofs.CertiAkita.QuadSuccessorHonest

/-!
# What a valid carried witness authenticates

An opening path fixed before the lanes can itself use noncanonical
digits. A second path can depend on all the answers. If the paths
and response agree where required, the contraction involves exactly
the source table and the pre-lane partials. Otherwise one of the two
paths or the A equation exhibits a bounded row disagreement.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)
open LinkPath (Hash)
open QuadFold (Issue Run point lanes)
open QuadPartial (e T recover liftCarrier contract G)
open QuadTrace (convolution)
open Cryptix.CertiWHIR (WhirHashOracle)
open WideAir (Public)
open Cryptix.CertiFRI.P3 (Digest64)
open QuadRootSplit (roots)
open QuadLane (rest)

open QuadFold (Table TableOpens Problem response)

structure ResponseConflict (s : Array F) (a : Profile) (z y : Response a) : Prop where
  different : z ≠ y
  same : QuadPartial.A s a z = QuadPartial.A s a y
  bounded : Certified z
  honest : ∀ j k, (y j k).valMinAbs.natAbs ≤ a.width*64*32768
  short : ∀ j k, (z j k - y j k).valMinAbs.natAbs ≤ 32768*span + a.width*64*32768

def Conflict (s cells : Array F) (out : Issue) (H : Hash) {a : Profile}
    (ref : Path (2*a.width)) (x : Witness a) : Prop :=
  Path.Conflict s x.source (sourcePath s cells a) ∨
  Path.Conflict s x.opening ref ∨
  ResponseConflict s a (decodeZ x.response) (response H out a cells)

variable {s cells : Array F} {k : Key} {out : Issue} {H : Hash}
    {a : Profile} {t : Table} {ref : Path (2*k.profile.width)} {x : Witness k.profile}

theorem response_cases {z : Response a} (ok : Certified z)
    (same : QuadPartial.A s a z = QuadPartial.A s a (response H out a cells)) :
    z = response H out a cells ∨ ResponseConflict s a z (response H out a cells) := by
  by_cases eq : z = response H out a cells
  · exact .inl eq
  have bounds := QuadFold.limbs H out a cells
  refine .inr ⟨eq,same,ok,fun j k => (bounds j k).1,?_⟩
  intro j k
  have hz := ok j k
  have hy := (bounds j k).1
  apply diff_le (by cases a <;> decide +kernel)
  omega

def comparison (k : Key) (cells : Array F) (out : Issue) (ref : Path (2*k.profile.width)) :
    Problem := ⟨k.profile,cells,point out,decodeE k.profile ref⟩

attribute [local irreducible] QuadPartial.A QuadPartial.T QuadPartial.contract
  decodeE decodeT QuadPartial.recover QuadTrace.convolution

theorem alternatives (table : TableOpens s k t) (range : ref.Ranged)
    (anchor : ref.Equations s out.opening) (rx : Ranged x) (ok : Equations s k out H x) :
    Conflict s t.cells out H ref x ∨
      ((comparison k t.cells out ref).Folded H out.challenge ∧
        recover k.profile (point out) (decodeE k.profile ref) = model out.checked.request.value) := by
  have canonical : (sourcePath s t.cells k.profile).Equations s k.row := by
    rw [← table.source]
    exact Path.canonical_eqns s _ _
  have ranged : (sourcePath s t.cells k.profile).Ranged := Path.canonical_ranged ..
  rcases Path.binding rx.source ranged ok.source canonical with src|hit
  case inr => exact .inl (.inl hit)
  rcases Path.binding rx.opening range ok.opening anchor with op|hit
  case inr => exact .inl (.inr (.inl hit))
  have image := ok.image
  rw [src,decodeT_source] at image
  have same := image.trans (QuadPartial.A_Z s t.cells k.profile (lanes H out k.profile)).symm
  rcases response_cases (certified rx.response) same with z|hit
  · have folded := ok.folded
    have direct := ok.direct
    rw [z,op] at folded
    rw [op] at direct
    exact .inr ⟨folded,direct⟩
  · exact .inl (.inr (.inr hit))

end Cryptix.CertiAkita.QuadSuccessor
