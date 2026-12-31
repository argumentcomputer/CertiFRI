import CryptixProofs.CertiAkita.V7PinDomain

/-!
# First-round physical address routing

Freeze the table outside the selected labels. This fixes the seed
reply. A measured attempt then determines the full round-one input,
and the digest returned by that input selects the 41 counters.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PinDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiWHIR.Hop3Air
open WireHash (Reply Right Table span)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash
open Cryptix.CertiAkita.Qrom

variable (sys : System5) (extra : ℕ)

abbrev Side := Complement sys extra → Reply
abbrev Active := Keys sys extra → Reply
abbrev World := Right sys extra → Reply

variable (outside : Table) (G : Side sys extra) (F : Active sys extra)

def combine : World sys extra := Restriction.merge (embed sys extra) G F
def transcript := WireHash.feed sys extra outside (combine sys extra G F)

theorem eval_label (T : World sys extra) (k : Physical.Key)
    (fits : (Physical.initialized k).2.size ≤ span sys extra) :
    WireHash.feed sys extra outside T k = toP3Digest
      (T (WireHash.rest (Profile.capped sys) extra (.inr k) fits)) := by
  let q := WireHash.rest (Profile.capped sys) extra (.inr k) fits
  let f := (Sum.elim (fun _ : OuterAir.Paired.Public.Domain => (default : Reply)) T) ∘
    (WireHash.reorder (Profile.capped sys) extra).symm
  change toP3Digest (WireHash.extend outside f q.val.val) = _
  rw [WireHash.extend_at]
  change toP3Digest (f (WireHash.reorder (Profile.capped sys) extra (.inr q))) = _
  rw [show f (WireHash.reorder (Profile.capped sys) extra (.inr q)) = T q by
    simp only [f,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]]

theorem active (x : Keys sys extra) :
    transcript sys extra outside G F (physical sys extra x) = toP3Digest (F x) := by
  rw [transcript,eval_label sys extra _ _ _ (fits sys extra x)]
  exact congrArg toP3Digest (Restriction.merge_on (embed sys extra) G F x)

theorem seed_fixed :
    transcript sys extra outside G F (Physical.initKey (v7BatchSeedBytes 0 sys.fri)) =
      toP3Digest (G (seed sys extra)) := by
  have small : (Physical.initialized (Physical.initKey (v7BatchSeedBytes 0 sys.fri))).2.size ≤
      span sys extra := (Physical.init_size ..).trans_le (le_trans (by decide) (WireHash.enough ..))
  rw [transcript,eval_label sys extra _ _ _ small]
  exact congrArg toP3Digest (Restriction.merge_off (embed sys extra) G F (seed sys extra))

variable (vk : Digest64) (a : Sponge.Attempt)

def choose : Option (Parent sys extra) :=
  let p := Physical.firstPending (Profile.capped sys) vk a
  if h : p.size ≤ span sys extra - 72 then
    some ⟨(toP3Digest (G (seed sys extra)),p),h⟩
  else none

theorem chosen (fit : (Physical.firstPending (Profile.capped sys) vk a).size ≤ span sys extra - 72) :
    ∃ m, choose sys extra G vk a = some m := by
  rw [choose]
  dsimp only
  rw [dite_eq_left fit]
  exact ⟨_,rfl⟩

theorem selected {m : Parent sys extra} (hit : choose sys extra G vk a = some m) :
    Physical.nextKey (transcript sys extra outside G F) (Profile.capped sys) vk a =
      absorption sys extra m := by
  unfold choose at hit
  dsimp only at hit
  split at hit
  · cases hit
    change Physical.Key.absorb 1
      (transcript sys extra outside G F (Physical.initKey (v7BatchSeedBytes 0 sys.fri))) _ = _
    rw [seed_fixed]
    rfl
  · contradiction

theorem vector (d : Reply) :
    OpeningDraw.short (OpeningDraw.stream (transcript sys extra outside G F) (toP3Digest d)) =
      (fun i : Fin 41 => toP3Digest (F (.inr (((),d),i)))) := by
  funext i
  rw [OpeningDraw.short,OpeningDraw.stream,toP3Digest_ofP3Digest]
  exact active sys extra outside G F (.inr (((),d),i))

def z (T : World sys extra) :=
  ((Physical.firstProgram (Profile.capped sys) vk a).run (WireHash.feed sys extra outside T)).1.toModel

def live (T : World sys extra) :=
  ((Physical.firstProgram (Profile.capped sys) vk a).run (WireHash.feed sys extra outside T)).2.ok = true

def draw (m : Parent sys extra) :=
  OpeningDraw.read41 (fun i => toP3Digest (F (.inr (((),F (.inl m)),i))))

theorem draw_iff {m : Parent sys extra} (hit : choose sys extra G vk a = some m) (x : Fp5Model) :
    draw sys extra F m = some x ↔ live sys extra outside vk a (combine sys extra G F) ∧
      z sys extra outside vk a (combine sys extra G F) = x := by
  have eq := OpeningDraw.success_iff (transcript sys extra outside G F) (Profile.capped sys) vk a x
  rw [selected sys extra outside G F vk a hit] at eq
  have link : transcript sys extra outside G F (absorption sys extra m) =
      toP3Digest (F (.inl m)) := active sys extra outside G F (.inl m)
  rw [link,OpeningDraw.read,vector] at eq
  exact eq

end Cryptix.CertiAkita.V7.PinDraw
