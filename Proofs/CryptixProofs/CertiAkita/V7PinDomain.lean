import CryptixProofs.CertiAkita.LinkedStreamBound
import CryptixProofs.CertiAkita.OracleComplement
import CryptixProofs.CertiAkita.V7WirePrice
import CryptixProofs.CertiAkita.V7OpeningDraw

/-!
# First physical v7 round as a linked subset of the byte oracle

The parent is exactly one whole round-one absorption. Its first
argument is the previous chaining state, followed by the pending
bytes. A child is one of the first 41 squeeze counters at the output
digest. The round-zero seed and all Merkle calls lie outside this
set. Each pair of distinct selected inputs has distinct addresses
after RFC personalization.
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

abbrev Parent := WireHash.Box (span sys extra - 72)
abbrev Keys := Linked.Address (Parent sys extra) Unit 40

def absorption (m : Parent sys extra) :=
  Physical.Key.absorb 1 m.val.1 m.val.2

def squeeze (d : Reply) (i : Fin 41) :=
  Physical.Key.squeeze 1 (toP3Digest d) i.val.toUInt64

def physical : Keys sys extra → Physical.Key
  | .inl m => absorption sys extra m
  | .inr ((_,d),i) => squeeze d i

theorem fits (x : Keys sys extra) :
    (Physical.initialized (physical sys extra x)).2.size ≤ span sys extra := by
  rcases x with m|⟨⟨_,d⟩,i⟩
  · change (Physical.payload (.absorb 1 m.val.1 m.val.2)).size ≤ _
    rw [Physical.absorb_size]
    have capacity : 18037 ≤ span sys extra := WireHash.enough ..
    have small : m.val.2.size ≤ span sys extra - 72 := m.property
    omega
  · exact WireHash.squeeze_size _ _ _ _ _

private theorem counter_inj {i j : Fin 41} (h : i.val.toUInt64 = j.val.toUInt64) : i = j := by
  have e := congrArg UInt64.toNat h
  change i.val % 2^64 = j.val % 2^64 at e
  rw [Nat.mod_eq_of_lt (i.isLt.trans (by decide)),Nat.mod_eq_of_lt (j.isLt.trans (by decide))] at e
  exact Fin.ext e

theorem physical_inj : Function.Injective (physical sys extra) := by
  rintro (m|⟨⟨⟨⟩,d⟩,i⟩) (n|⟨⟨⟨⟩,t⟩,j⟩) h
  · have eq := Physical.Key.absorb.inj h
    exact congrArg Sum.inl (Subtype.ext (Prod.ext eq.2.1 eq.2.2))
  · contradiction
  · contradiction
  · have eq := Physical.Key.squeeze.inj h
    rw [toP3Digest_injective eq.2.1,counter_inj eq.2.2]

def embed : Keys sys extra ↪ Right sys extra where
  toFun x := WireHash.rest (Profile.capped sys) extra (.inr (physical sys extra x)) (fits sys extra x)
  inj' := by
    intro x y eq
    apply physical_inj sys extra
    apply Physical.initialized_injective
    exact congrArg (fun v : Right sys extra => v.val.val) eq

abbrev Complement := Restriction.Extra (embed sys extra)

theorem distinct (d : Digest64) (seed : ByteArray) (x : Keys sys extra) :
    physical sys extra x ≠ .absorb 0 d seed := by
  rcases x with m | ⟨⟨u,v⟩,i⟩ <;> simp [physical,absorption,squeeze]

theorem outside_seed (seed : ByteArray)
    (fit : (Physical.initialized (Physical.initKey seed)).2.size ≤ span sys extra) :
    WireHash.rest (Profile.capped sys) extra (.inr (Physical.initKey seed)) fit ∉
      Set.range (embed sys extra) := by
  rintro ⟨x,eq⟩
  apply distinct sys extra _ seed x
  exact Physical.initialized_injective (congrArg (fun v : Right sys extra => v.val.val) eq)

def seed : Complement sys extra := by
  let b := v7BatchSeedBytes 0 sys.fri
  have ok : (Physical.initialized (Physical.initKey b)).2.size ≤ span sys extra :=
    (Physical.init_size ..).trans_le (le_trans (by decide) (WireHash.enough ..))
  exact ⟨_,outside_seed sys extra b ok⟩

theorem outside_tree (q : Merkle.Query) (fit) :
    WireHash.rest (Profile.capped sys) extra (.inl q) fit ∉ Set.range (embed sys extra) := by
  rintro ⟨x,eq⟩
  exact WireHash.apart q (physical sys extra x)
    (congrArg (fun v : Right sys extra => v.val.val.1) eq.symm)

end Cryptix.CertiAkita.V7.PinDraw
