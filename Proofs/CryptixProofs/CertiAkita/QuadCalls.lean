import CryptixProofs.CertiAkita.QuadRun
import CryptixProofs.CertiAkita.QuadCallPath
import CryptixProofs.CertiAkita.QuadCallSigns

/-!
# Complete digest support for one accepted quadratic request

The finite set controls the entire reduction output, including the
session and extension point. The estimate includes failed Goldilocks
trials. The AIR remains fixed and the opening remains unauthenticated.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadCalls

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open LinkDigest (Space toDigest)
open LinkPath (Hash)
open LinkCoin.Calls (blocks)
open QuadPath (channel parent drawPlace)
open QuadWire (Header Progress)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open QuadCheck (Packet reduceWith)
open QuadKernel (Checked)
open QuadGame (Run)

variable {H : Hash} {A : WhirHashOracle} {x : WideAir.Public} {b : Packet}
    {o : OuterAirTransparentResult} {c : Checked} {a : LinkAxis.Axes}

attribute [local irreducible] QuadWire.header? QuadKernel.axes?
  QuadKernel.factor? QuadCheck.prepareWith QuadPath.channel LinkAxis.nv?

theorem stable (r : Run A x b H o c a) :
    Access H (86 + 4*2^(c.header.nv/2) + 2*c.header.nv)
      ((379+b.air.size)/128 + 227 + 4*2^(c.header.nv/2) + 3*c.header.nv)
      (fun G => reduceWith A (channel G) x b = some (o,c)) := by
  have cap : c.header.nv ≤ 32 := by have := r.header.selected; omega
  have path := rounds (j := c.header.nv) (t := c.header) (H := H)
    r.header.length cap le_rfl r.rounds
  have acc := (((header r.header).and (session H o.root0 c.endState.state)).and
    (factor r.header.selected r.factor)).and path
  refine acc.map ?_
  rintro G ⟨⟨⟨read,hs⟩,fac⟩,walk⟩
  change QuadWire.rounds? (channel G) c.header b.quad = some c.endState at walk
  refine (QuadCheck.reduce_iff ..).mpr ⟨c.request.value,r.value,r.prepared,?_⟩
  simp only [QuadKernel.reduce?,r.dim,read,walk,r.axes,fac,guard,ite_eq_left r.endEq,
    hs,← r.session,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  rw [← r.point]

private theorem distinct (xs : List Space) :
    ∑ z ∈ xs.toFinset, blocks z ≤ (xs.map blocks).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases old : z ∈ zs.toFinset
    · rw [Finset.insert_eq_of_mem old]
      exact ih.trans (Nat.le_add_left ..)
    · rw [Finset.sum_insert old]
      exact Nat.add_le_add_left ih _

def Supported (H : Hash) (A : WhirHashOracle) (x : WideAir.Public) (b : Packet)
    (o : OuterAirTransparentResult) (c : Checked) : Prop :=
  ∃ s : Finset Space, s.card ≤ 262294 ∧ (∑ z ∈ s, blocks z) ≤ 270661 ∧
    (c.header.nv = 30 → s.card ≤ 131218 ∧ (∑ z ∈ s, blocks z) ≤ 139583) ∧
    ∀ G : Hash, (∀ q ∈ s, G q = H q) → reduceWith A (channel G) x b = some (o,c)

theorem supported (ok : reduceWith A (channel H) x b = some (o,c)) :
    Supported H A x b o c := by
  obtain ⟨a,r⟩ := QuadGame.run ok
  obtain ⟨xs,len,work,eq⟩ := stable r
  refine ⟨xs.toFinset,?_,?_,?_,fun G h => eq G (fun _ m => h _ (List.mem_toFinset.mpr m))⟩
  · apply (List.toFinset_card_le xs).trans
    rw [len]
    rcases r.header.selected with h | h <;> rw [h] <;> decide +kernel
  · apply (distinct xs).trans
    rw [work]
    have size := r.header.airBound
    rcases r.header.selected with h | h <;> rw [h]
    · rw [show 2^(30/2) = (32768 : ℕ) by decide]; omega
    · rw [show 2^(32/2) = (65536 : ℕ) by decide]; omega
  · intro small
    refine ⟨(List.toFinset_card_le xs).trans ?_,(distinct xs).trans ?_⟩
    · rw [len,small]; decide +kernel
    · have size := r.header.airBound
      rw [work,small,show 2^(30/2) = (32768 : ℕ) by decide]
      omega

theorem supported_of_run (r : Run A x b H o c a) : Supported H A x b o c := by
  obtain ⟨_,_,_,stable⟩ := stable r
  exact supported (stable H fun _ _ => rfl)

end Cryptix.CertiAkita.QuadCalls
