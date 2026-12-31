import Cryptix.Merkle.Blake2b8Way
import Cryptix.CertiBlake2b.P3Bridge
import CryptixProofs.CertiAkita.V7SampleWords
import CryptixProofs.CertiFRI.P3.EncodingInjective
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model
import CryptixProofs.CertiFRI.P3.V7TranscriptSound

/-!
# The transparent v7 Merkle instance of the pinned STARK verifier

Both pruned verifiers use the same binary Merkle tree. One FRI row
is the concatenation of its elements' five base coordinates in order.
The base and FRI rows share a leaf domain. A digest pair uses the node
domain. Injectivity concerns the personalized messages submitted to
BLAKE2b, with no assumption about injectivity of the digest outputs.
-/

namespace Cryptix.CertiAkita.V7.Merkle

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Oracle Cryptix.Merkle.Blake2b8Way
open Cryptix.CertiBlake2b.P3Bridge
abbrev Query := HashQuery Fp5Model Digest64

def base : Goldilocks → Fp5Model := GoldilocksExt5.starkModel.base.toModel

def project (x : Fp5Model) : Goldilocks := (V7Sample.model.symm x).c0

theorem project_base (a : Goldilocks) : project (base a) = a := by
  have h : base a = V7Sample.model (GoldilocksExt5.embed a) :=
    (GoldilocksExt5.starkModel.embed a).symm
  rw [project, h, Equiv.symm_apply_apply]
  rfl

theorem base_length (xs : Array Goldilocks) : (baseRowBytes xs).size = 8 * xs.size :=
  Encoding.rowBytes_size xs

def flatten (xs : Array GoldilocksExt5) : Array Goldilocks := xs.flatMap GoldilocksExt5.toBasis

theorem ext_flatten (xs : Array GoldilocksExt5) :
    ext5RowBytes xs = baseRowBytes (flatten xs) := by
  unfold ext5RowBytes baseRowBytes flatten
  rw [Array.foldl_flatMap]
  rfl

theorem flatten_size (xs : Array GoldilocksExt5) : (flatten xs).size = 5 * xs.size := by
  rw [flatten, ← Array.length_toList, Array.toList_flatMap, ← Array.length_toList]
  induction xs.toList with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    change 5 + 5 * xs.length = _
    omega

theorem ext_length (xs : Array GoldilocksExt5) : (ext5RowBytes xs).size = 40 * xs.size := by
  rw [ext_flatten, base_length, flatten_size]
  omega

theorem flatten_injective : Function.Injective flatten := by
  intro xs ys h
  apply Array.toList_inj.mp
  apply_fun Array.toList at h
  rw [flatten, flatten, Array.toList_flatMap, Array.toList_flatMap] at h
  generalize xs.toList = ls at *
  generalize ys.toList = rs at *
  induction ls generalizing rs with
  | nil => cases rs <;> simp_all [GoldilocksExt5.toBasis]
  | cons x xs ih =>
    cases rs with
    | nil => simp [GoldilocksExt5.toBasis] at h
    | cons y ys =>
      rcases x with ⟨a,b,c,d,e⟩
      rcases y with ⟨u,v,w,z,t⟩
      simp only [List.flatMap_cons, GoldilocksExt5.toBasis, List.toList_toArray,
        List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rest⟩ := h
      rw [ih ys rest]

theorem base_injective : Function.Injective baseRowBytes :=
  fun _ _ h => DomainSep.rowBytes_injective h

theorem ext_injective : Function.Injective ext5RowBytes := by
  intro x y h
  rw [ext_flatten, ext_flatten] at h
  exact flatten_injective (base_injective h)

/-- A real leaf contains a multiple of eight bytes. The other branch
completes the mathematical oracle on rows outside the base subfield
using a length congruent to one modulo eight. It is unreachable from
both executable hashers. -/
def rowBytes (xs : Array Fp5Model) : ByteArray :=
  let ys := xs.map project
  if ys.map base = xs then baseRowBytes ys
  else (ext5RowBytes (xs.map V7Sample.model.symm)).push 0

theorem row_base (xs : Array Goldilocks) :
    rowBytes (xs.map base) = baseRowBytes xs := by
  have h : (xs.map base).map project = xs := by
    rw [Array.map_map, show project ∘ base = id from funext project_base, Array.map_id]
  simp only [rowBytes, h, ↓reduceIte]

theorem row_fri (xs : Array GoldilocksExt5) :
    rowBytes ((xs.flatMap (ExtensionOps.toBasis (F := Goldilocks))).map base) =
      ext5RowBytes xs := by
  rw [row_base]
  exact (ext_flatten xs).symm

private theorem disjoint (xs : Array Goldilocks) (ys : Array GoldilocksExt5) :
    baseRowBytes xs ≠ (ext5RowBytes ys).push 0 := by
  intro h
  have e := congrArg ByteArray.size h
  rw [base_length, ByteArray.size_push, ext_length] at e
  omega

private theorem unpush {a b : ByteArray} (h : a.push 0 = b.push 0) : a = b := by
  have e := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.push, Array.toList_push, List.append_cancel_right_eq] at e
  exact ByteArray.ext (Array.toList_inj.mp e)

theorem row_injective : Function.Injective rowBytes := by
  intro xs ys h
  simp only [rowBytes] at h
  split_ifs at h with hx hy
  · exact hx.symm.trans ((congrArg (Array.map base) (base_injective h)).trans hy)
  · exact (disjoint _ _ h).elim
  · exact (disjoint _ _ h.symm).elim
  · have e := congrArg (Array.map V7Sample.model) (ext_injective (unpush h))
    simpa only [Array.map_map, Equiv.self_comp_symm, Array.map_id] using e

def domain : Query → Blake2bDomain
  | .rows _ => .v7MerkleLeaf
  | .node _ _ => .v7MerkleCompress

def payload : Query → ByteArray
  | .rows xs => rowBytes xs
  | .node a b => a.toBytes ++ b.toBytes

/-- The first component is the RFC 7693 personalization parameter.
The second component is the actual message passed to BLAKE2b. -/
def preimage (q : Query) : ByteArray × ByteArray :=
  ((domain q).personalBytes, payload q)

private theorem digest_injective : Function.Injective Digest64.toBytes := by
  intro a b h
  apply ofP3Digest_injective
  apply Cryptix.CertiBlake2b.Digest64.toBytes_injective
  simpa only [toBytes_ofP3Digest] using h

private theorem pair_injective {a b u v : Digest64}
    (h : a.toBytes ++ b.toBytes = u.toBytes ++ v.toBytes) : a = u ∧ b = v := by
  have e := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at e
  have len : a.toBytes.data.toList.length = u.toBytes.data.toList.length := by
    rw [Array.length_toList, Array.length_toList]
    exact (Digest64.toBytes_size a).trans (Digest64.toBytes_size u).symm
  obtain ⟨left, right⟩ := List.append_inj e len
  exact ⟨digest_injective (ByteArray.ext (Array.toList_inj.mp left)),
    digest_injective (ByteArray.ext (Array.toList_inj.mp right))⟩

private theorem separate {a b : Query} (h : domain a = domain b) (e : payload a = payload b) :
    a = b := by
  cases a <;> cases b
  · exact congrArg HashQuery.rows (row_injective e)
  · contradiction
  · contradiction
  · obtain ⟨rfl, rfl⟩ := pair_injective e
    rfl

theorem preimage_injective : Function.Injective preimage := by
  intro a b h
  exact separate (blake2bDomain_personalBytes_injective (congrArg Prod.fst h)) (congrArg Prod.snd h)

/-- The RFC personalization padding also preserves separation. -/
theorem initialized_injective : Function.Injective
    (fun q : Query => ((domain q).initState, payload q)) := by
  intro a b h
  exact separate (blake2bDomain_initState_injective (congrArg Prod.fst h)) (congrArg Prod.snd h)

def physical (q : Query) : Digest64 :=
  Blake2b.hashWithPersonal (preimage q).1 (preimage q).2

theorem physical_certi (q : Query) :
    physical q = toP3Digest (Cryptix.CertiBlake2b.hashWithPersonal
      (preimage q).1 (preimage q).2) := (hashWithPersonal_eq _ _).symm

theorem physical_base (xs : Array Goldilocks) :
    physical (.rows (xs.map base)) = v7BaseHasher.hashRows xs := by
  change Blake2bDomain.v7MerkleLeaf.hashBytes (rowBytes (xs.map base)) = _
  rw [row_base]
  rfl

theorem physical_fri (xs : Array GoldilocksExt5) :
    physical (.rows ((xs.flatMap (ExtensionOps.toBasis (F := Goldilocks))).map base)) =
      v7Ext5Hasher.hashRows xs := by
  change Blake2bDomain.v7MerkleLeaf.hashBytes
    (rowBytes ((xs.flatMap (ExtensionOps.toBasis (F := Goldilocks))).map base)) = _
  rw [row_fri]
  rfl

theorem physical_node (a b : Digest64) :
    physical (.node a b) = Blake2bDomain.v7MerkleCompress.compressPair a b := by
  have pair := hashPair64WithPersonal_eq Blake2bDomain.v7MerkleCompress.personalBytes
    (ofP3Digest a) (ofP3Digest b)
  rw [Cryptix.CertiBlake2b.hashPair64WithSaltPersonal_eq_hashWithSaltPersonal,
    toBytes_ofP3Digest, toBytes_ofP3Digest, toP3Digest_ofP3Digest, toP3Digest_ofP3Digest] at pair
  exact (physical_certi _).trans pair

def hasher : MerkleHasher Fp5Model Digest64 where
  hashRows xs := physical (.rows xs)
  compress a b := physical (.node a b)

/-- The verifier only reaches base-subfield coordinate arrays and
binary digest pairs. In particular it never reaches the auxiliary
encoding of an arbitrary quintic row in `rowBytes`. -/
structure Agrees (H : MerkleHasher Fp5Model Digest64) : Prop where
  rows (xs : Array Goldilocks) : H.hashRows (xs.map base) = physical (.rows (xs.map base))
  node (a b : Digest64) : H.compress a b = physical (.node a b)

theorem agrees : Agrees hasher := by
  constructor <;> intros <;> simp only [hasher]

variable {H : MerkleHasher Fp5Model Digest64}

theorem Agrees.input (h : Agrees H) :
    v7BaseHasher = inputHasher GoldilocksExt5.starkModel.toFieldModel H := by
  have rows : v7BaseHasher.hashRows = (inputHasher GoldilocksExt5.starkModel.toFieldModel H).hashRows :=
    funext fun xs => (physical_base xs).symm.trans (h.rows xs).symm
  have nodes : v7BaseHasher.compress = H.compress :=
    funext fun a => funext fun b => (physical_node a b).symm.trans (h.node a b).symm
  exact congrArg₂ MerkleHasher.mk rows nodes

theorem Agrees.fri (h : Agrees H) :
    v7Ext5Hasher = friHasher GoldilocksExt5.starkModel.toFieldModel H := by
  have rows : v7Ext5Hasher.hashRows = (friHasher GoldilocksExt5.starkModel.toFieldModel H).hashRows :=
    funext fun xs => (physical_fri xs).symm.trans (h.rows (flatten xs)).symm
  have nodes : v7Ext5Hasher.compress = H.compress :=
    funext fun a => funext fun b => (physical_node a b).symm.trans (h.node a b).symm
  exact congrArg₂ MerkleHasher.mk rows nodes

theorem input_eq : v7InputMmcs =
    prunedMmcs (inputHasher GoldilocksExt5.starkModel.toFieldModel hasher) :=
  congrArg prunedMmcs agrees.input

theorem fri_eq : v7FriMmcs =
    prunedMmcs (friHasher GoldilocksExt5.starkModel.toFieldModel hasher) :=
  congrArg prunedMmcs agrees.fri

end Cryptix.CertiAkita.V7.Merkle
