import CryptixProofs.CertiAkita.V7PinSample
import CryptixProofs.CertiAkita.V7LookupDrawSize
import CryptixProofs.CertiAkita.LinkedPathBound

/-!
# Physical inputs for the shared lookup chain

Reserve every nonzero-round absorption up to the cap and
the first 41 squeeze counters of the round under consideration.
Every other reply, including the round-zero seed, the earlier
squeeze tapes and all Merkle evaluations, can be held fixed.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PrefixChain

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiWHIR.Hop3Air
open WireHash (Reply Right Table span)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash
open Cryptix.CertiAkita.Qrom
open PinDraw (World Pre Valid)
open Qrom.Chain (Address Row)
open Physical (Key)

variable (sys : System5) (extra : ℕ) (r : UInt64)

/-- Zero-based index of a nonzero physical UInt64 round. -/
abbrev Phase := Fin 18446744073709551615

abbrev Parent := Phase × PinDraw.Parent sys extra
abbrev Keys := Address (Parent sys extra) 40
abbrev Active := Chain.Oracle (Parent sys extra) 40
abbrev Rows := Chain.Key (Parent sys extra) → Row 40

def epoch (j : Phase) := (j.val+1).toUInt64

theorem epoch_inj : Function.Injective epoch := by
  intro j k h
  have e := congrArg UInt64.toNat h
  change (j.val+1) % 2^64 = (k.val+1) % 2^64 at e
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at e
  exact Fin.ext (Nat.succ.inj e)

theorem epoch_pos (j : Phase) : epoch j ≠ 0 := by
  intro e
  have h := congrArg UInt64.toNat e
  change (j.val+1) % 2^64 = 0 at h
  have hi := j.isLt
  rw [Nat.mod_eq_of_lt (by omega)] at h
  omega

def prev (m : Parent sys extra) := ofP3Digest m.2.val.1

def parent (m : Parent sys extra) := Key.absorb (epoch m.1) m.2.val.1 m.2.val.2

def label : Keys sys extra → Key
  | .inl m => parent sys extra m
  | .inr ((_,d),i) => .squeeze r (toP3Digest d) i.val.toUInt64

theorem capacity (x : Keys sys extra) :
    (Physical.initialized (label sys extra r x)).2.size ≤ span sys extra := by
  rcases x with ⟨j,m⟩ | ⟨⟨_,d⟩,i⟩
  · change (Physical.payload (.absorb (epoch j) m.val.1 m.val.2)).size ≤ _
    rw [Physical.absorb_size]
    have lower : 18037 ≤ span sys extra := WireHash.enough ..
    have fit : m.val.2.size ≤ span sys extra - 72 := m.property
    omega
  · exact WireHash.squeeze_size ..

theorem label_inj : Function.Injective (label sys extra r) := by
  rintro (⟨a,u⟩|⟨⟨⟨⟩,d⟩,i⟩) (⟨b,v⟩|⟨⟨⟨⟩,t⟩,j⟩) e
  · have h := Key.absorb.inj e
    exact congrArg Sum.inl (Prod.ext (epoch_inj h.1) (Subtype.ext (Prod.ext h.2.1 h.2.2)))
  · contradiction
  · contradiction
  · have h := Key.squeeze.inj e
    have same := congrArg UInt64.toNat h.2.2
    change i.val % 2^64 = j.val % 2^64 at same
    rw [Nat.mod_eq_of_lt (i.isLt.trans (by decide)),Nat.mod_eq_of_lt (j.isLt.trans (by decide))] at same
    rw [toP3Digest_injective h.2.1,Fin.ext same]

def embed : Keys sys extra ↪ Right sys extra where
  toFun x := WireHash.rest (Profile.capped sys) extra (.inr (label sys extra r x))
    (capacity sys extra r x)
  inj' := fun _ _ eq => label_inj sys extra r
    (Physical.initialized_injective (congrArg (fun t : Right sys extra => t.val.val) eq))

abbrev Side := Restriction.Extra (embed sys extra r) → Reply

def seed : Restriction.Extra (embed sys extra r) := by
  let b := v7BatchSeedBytes 0 sys.fri
  have ok : (Physical.initialized (Physical.initKey b)).2.size ≤ span sys extra :=
    (Physical.init_size ..).trans_le (le_trans (by decide) (WireHash.enough ..))
  refine ⟨WireHash.rest (Profile.capped sys) extra (.inr (Physical.initKey b)) ok,?_⟩
  rintro ⟨x,e⟩
  have h : label sys extra r x = Physical.initKey b :=
    Physical.initialized_injective (congrArg (fun t : Right sys extra => t.val.val) e)
  rcases x with m | ⟨⟨_,_⟩,_⟩
  · exact epoch_pos m.1 (Key.absorb.inj h).1
  · contradiction

variable (outside : Table) (G : Side sys extra r) (F : Active sys extra)

def world := Restriction.merge (embed sys extra r) G F
def transcript := WireHash.feed sys extra outside (world sys extra r G F)
def frozen := transcript sys extra r outside G (fun _ => Cryptix.CertiBlake2b.Digest64.zero)

theorem on_image (x : Keys sys extra) :
    transcript sys extra r outside G F (label sys extra r x) = toP3Digest (F x) := by
  rw [transcript,PinDraw.eval_label sys extra outside _ _ (capacity sys extra r x)]
  exact congrArg toP3Digest (Restriction.merge_on (embed sys extra r) G F x)

theorem initial :
    transcript sys extra r outside G F (Physical.initKey (v7BatchSeedBytes 0 sys.fri)) =
      toP3Digest (G (seed sys extra r)) := by
  have fit : (Physical.initialized (Physical.initKey (v7BatchSeedBytes 0 sys.fri))).2.size ≤
      span sys extra := (Physical.init_size ..).trans_le (le_trans (by decide) (WireHash.enough ..))
  rw [transcript,PinDraw.eval_label sys extra _ _ _ fit]
  exact congrArg toP3Digest (Restriction.merge_off (embed sys extra r) G F (seed sys extra r))

theorem other {t : UInt64} (ne : t ≠ r) (d : Digest64) (i : UInt64) :
    frozen sys extra r outside G (.squeeze t d i) =
      transcript sys extra r outside G F (.squeeze t d i) := by
  have off : WireHash.squeeze sys extra t d i ∉ Set.range (embed sys extra r) := by
    rintro ⟨x,h⟩
    have same : label sys extra r x = .squeeze t d i :=
      Physical.initialized_injective (congrArg (fun a : Right sys extra => a.val.val) h)
    rcases x with m | ⟨⟨_,_⟩,_⟩
    · contradiction
    · exact ne (Key.squeeze.inj same).1.symm
  rw [frozen,transcript,transcript,WireHash.reads,WireHash.reads]
  exact congrArg toP3Digest (Restriction.merge_unique _ G _ _ off)

theorem short (d : Reply) :
    OpeningDraw.short (LookupDraw.streamAt (transcript sys extra r outside G F) r (toP3Digest d)) =
      (fun i : Fin 41 => toP3Digest (F (.inr (((),d),i)))) := by
  funext i
  rw [OpeningDraw.short,LookupDraw.streamAt,toP3Digest_ofP3Digest]
  exact on_image sys extra r outside G F (.inr (((),d),i))

end Cryptix.CertiAkita.V7.PrefixChain
