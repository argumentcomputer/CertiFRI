import CryptixProofs.CertiAkita.V7RecordSample

/-!
# Physical domain for the entire tensor schedule

The active keys comprise all bounded post-seed absorptions and
the first 1,280 counters of round six. The other squeeze rounds
and the entire Merkle function are fixed in the complement.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery.Wide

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

open PrefixChain (Parent parent prev epoch epoch_inj epoch_pos)

variable (sys : System5) (extra : ℕ)

abbrev Keys := Address (Parent sys extra) 1279
abbrev Active := Chain.Oracle (Parent sys extra) 1279

def label : Keys sys extra → Key
  | .inl m => parent sys extra m
  | .inr ((_,d),i) => .squeeze 6 (toP3Digest d) i.val.toUInt64

theorem capacity (x : Keys sys extra) :
    (Physical.initialized (label sys extra x)).2.size ≤ span sys extra := by
  rcases x with ⟨j,m⟩ | ⟨⟨_,d⟩,i⟩
  · change (Physical.payload (.absorb (epoch j) m.val.1 m.val.2)).size ≤ _
    rw [Physical.absorb_size]
    have lower : 18037 ≤ span sys extra := WireHash.enough ..
    have fit : m.val.2.size ≤ span sys extra - 72 := m.property
    omega
  · exact WireHash.squeeze_size ..

theorem label_inj : Function.Injective (label sys extra) := by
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
  toFun x := WireHash.rest (Profile.capped sys) extra (.inr (label sys extra x))
    (capacity sys extra x)
  inj' := fun _ _ eq => label_inj sys extra
    (Physical.initialized_injective (congrArg (fun t : Right sys extra => t.val.val) eq))

abbrev Side := Restriction.Extra (embed sys extra) → Reply

def seed : Restriction.Extra (embed sys extra) := by
  let b := v7BatchSeedBytes 0 sys.fri
  have ok : (Physical.initialized (Physical.initKey b)).2.size ≤ span sys extra :=
    (Physical.init_size ..).trans_le (le_trans (by decide) (WireHash.enough ..))
  refine ⟨WireHash.rest (Profile.capped sys) extra (.inr (Physical.initKey b)) ok,?_⟩
  rintro ⟨x,e⟩
  have h : label sys extra x = Physical.initKey b :=
    Physical.initialized_injective (congrArg (fun t : Right sys extra => t.val.val) e)
  rcases x with m | ⟨⟨_,_⟩,_⟩
  · exact epoch_pos m.1 (Key.absorb.inj h).1
  · contradiction

variable (outside : Table) (G : Side sys extra) (F : Active sys extra)

def world := Restriction.merge (embed sys extra) G F
def transcript := WireHash.feed sys extra outside (world sys extra G F)
def frozen := transcript sys extra outside G (fun _ => Cryptix.CertiBlake2b.Digest64.zero)

theorem on_image (x : Keys sys extra) :
    transcript sys extra outside G F (label sys extra x) = toP3Digest (F x) := by
  rw [transcript,PinDraw.eval_label sys extra outside _ _ (capacity sys extra x)]
  exact congrArg toP3Digest (Restriction.merge_on (embed sys extra) G F x)

theorem initial :
    transcript sys extra outside G F (Physical.initKey (v7BatchSeedBytes 0 sys.fri)) =
      toP3Digest (G (seed sys extra)) := by
  have fit : (Physical.initialized (Physical.initKey (v7BatchSeedBytes 0 sys.fri))).2.size ≤
      span sys extra := (Physical.init_size ..).trans_le (le_trans (by decide) (WireHash.enough ..))
  rw [transcript,PinDraw.eval_label sys extra _ _ _ fit]
  exact congrArg toP3Digest (Restriction.merge_off (embed sys extra) G F (seed sys extra))

theorem other {t : UInt64} (ne : t ≠ 6) (d : Digest64) (i : UInt64) :
    frozen sys extra outside G (.squeeze t d i) =
      transcript sys extra outside G F (.squeeze t d i) := by
  have off : WireHash.squeeze sys extra t d i ∉ Set.range (embed sys extra) := by
    rintro ⟨x,h⟩
    have same : label sys extra x = .squeeze t d i :=
      Physical.initialized_injective (congrArg (fun a : Right sys extra => a.val.val) h)
    rcases x with m | ⟨⟨_,_⟩,_⟩
    · contradiction
    · exact ne (Key.squeeze.inj same).1.symm
  rw [frozen,transcript,transcript,WireHash.reads,WireHash.reads]
  exact congrArg toP3Digest (Restriction.merge_unique _ G _ _ off)

theorem tree_eq (T : World sys extra) :
    PrefixPrice.frozen sys extra outside (embed sys extra)
      (Restriction.outside (embed sys extra) T) = PrefixPrice.tree sys extra outside T := by
  refine PrefixPrice.unchanged sys extra outside _ ?_ T
  intro q fit
  rintro ⟨x,eq⟩
  exact WireHash.apart q (label sys extra x) (congrArg (fun v : Right sys extra => v.val.val.1) eq.symm)

end Cryptix.CertiAkita.V7.Recovery.Wide
