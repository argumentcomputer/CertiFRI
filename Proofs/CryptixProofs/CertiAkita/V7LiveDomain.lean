import CryptixProofs.CertiAkita.V7LiveScalar
import CryptixProofs.CertiAkita.V7TensorDomain

/-!
# Physical Merkle addresses and a selected challenge in one experiment

The first summand includes every Merkle label whose initialized
message is within the public cap. The second summand reuses the
selected absorb and squeeze addresses. A seed key is available
outside both images, even for the widest tensor reader.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.LiveRows

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiAkita.Qrom
open Oracle (FractionLE Balanced)
open RowLog (Log Query Collision Distinct)
open Chain (Row)
open scoped Classical

set_option exponentiation.threshold 1024

open PrefixChain (Parent)
open WireHash (Reply Right span)
open scoped Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

variable (sys : System5) (extra : ℕ)

abbrev MerkleKey := {q : Query // (RowLog.key q).2.size ≤ span sys extra}

def label : MerkleKey sys extra ↪ Query := ⟨Subtype.val,Subtype.val_injective⟩

def tree : MerkleKey sys extra ↪ Right sys extra where
  toFun q := WireHash.rest (Profile.capped sys) extra (.inl q.val) q.property
  inj' := by
    intro q r eq
    exact Subtype.ext (RowLog.key_injective (congrArg (fun x => x.val.val) eq))

scoped instance finite : Fintype (MerkleKey sys extra) := Fintype.ofInjective _ (tree sys extra).injective

variable {sys extra} {k : ℕ}

structure Selection (sys : System5) (extra k : ℕ) where
  inputs : Chain.Address (Parent sys extra) k ↪ Right sys extra
  labelAt : ∀ x, ∃ t, (inputs x).val.val = Physical.initialized t
  seed : Restriction.Extra inputs
  init : ∃ t, seed.val.val.val = Physical.initialized t

def fields (sys : System5) (extra : ℕ) (r : UInt64) : Selection sys extra 40 where
  inputs := PrefixChain.embed sys extra r
  labelAt x := ⟨PrefixChain.label sys extra r x,rfl⟩
  seed := PrefixChain.seed sys extra r
  init := ⟨Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri),rfl⟩

def wide (sys : System5) (extra : ℕ) : Selection sys extra 1279 where
  inputs := Recovery.Wide.embed sys extra
  labelAt x := ⟨Recovery.Wide.label sys extra x,rfl⟩
  seed := Recovery.Wide.seed sys extra
  init := ⟨Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri),rfl⟩

namespace Selection

variable (s : Selection sys extra k)

theorem disjoint (x : Chain.Address (Parent sys extra) k) (q : MerkleKey sys extra) :
    tree sys extra q ≠ s.inputs x := by
  intro same
  obtain ⟨t,h⟩ := s.labelAt x
  exact WireHash.apart q.val t (congrArg (fun a => a.val.val.1) same |>.trans (congrArg Prod.fst h))

def joint : Address (MerkleKey sys extra) (Parent sys extra) k ↪ Right sys extra where
  toFun := Sum.elim (tree sys extra) s.inputs
  inj' := by
    rintro (a|x) (b|y) h
    · exact congrArg Sum.inl ((tree sys extra).injective h)
    · exact (s.disjoint y a h).elim
    · exact (s.disjoint x b h.symm).elim
    · exact congrArg Sum.inr (s.inputs.injective h)

def outside : Restriction.Extra s.joint := by
  refine ⟨s.seed.val,?_⟩
  rintro ⟨q|x,eq⟩
  · obtain ⟨t,h⟩ := s.init
    exact WireHash.apart q.val t (congrArg (fun a => a.val.val.1) eq |>.trans (congrArg Prod.fst h))
  · exact s.seed.property ⟨x,eq⟩

abbrev Other := Restriction.Extra s.joint → Reply

theorem tree_read (G : s.Other) (F : Address (MerkleKey sys extra) (Parent sys extra) k → Reply)
    (q : MerkleKey sys extra) :
    Restriction.merge s.joint G F (tree sys extra q) = F (.inl q) :=
  Restriction.merge_on s.joint G F (.inl q)

theorem chain_read (G : s.Other) (F : Address (MerkleKey sys extra) (Parent sys extra) k → Reply)
    (x : Chain.Address (Parent sys extra) k) :
    Restriction.merge s.joint G F (s.inputs x) = F (.inr x) :=
  Restriction.merge_on s.joint G F (.inr x)

end Selection
end Cryptix.CertiAkita.V7.LiveRows
