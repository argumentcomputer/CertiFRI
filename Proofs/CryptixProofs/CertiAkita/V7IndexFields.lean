import CryptixProofs.CertiAkita.V7IndexBits

/-!
# Typed v7 observations and bounded Merkle messages

An observation is two type bits followed by a 64-byte field. A base
element occupies its first eight bytes, a quintic element forty, and
a digest all sixty-four. The complete list length precedes the slots.
A Merkle message retains the complete payload, including the explicit
extension for ideal rows outside the base subfield.
-/

namespace Cryptix.CertiAkita.V7.Index

open Meter (Word)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.Merkle.Blake2b8Way

abbrev Obs := Observation Goldilocks GoldilocksExt5 Digest64

def observation : Obs → Word 514
  | .base x => tag false false (bytes 64 (baseRowBytes #[x]))
  | .ext y => tag false true (bytes 64 (ext5RowBytes #[y]))
  | .digest d => tag true false (digest d)

private theorem base_size (x : Goldilocks) : (baseRowBytes #[x]).size = 8 := by
  rw [Merkle.base_length]
  rfl

private theorem ext_size (x : GoldilocksExt5) : (ext5RowBytes #[x]).size = 40 := by
  rw [Merkle.ext_length]
  rfl

theorem observation_inj : Function.Injective observation := by
  intro x y h
  cases x <;> cases y <;> simp only [observation] at h <;>
    obtain ⟨a,b,eq⟩ := tag_inj h <;> try contradiction
  · rename_i u v
    have same := Merkle.base_injective (bytes_inj ((base_size u).trans (base_size v).symm)
      ((base_size u).le.trans (by decide)) eq)
    simpa using same
  · rename_i u v
    have same := Merkle.ext_injective (bytes_inj ((ext_size u).trans (ext_size v).symm)
      ((ext_size u).le.trans (by decide)) eq)
    simpa using same
  · rw [digest_inj eq]

def slots (cap : ℕ) (l : List Obs) : Word (cap*514) := fun i =>
  let pair : Fin cap × Fin 514 := finProdFinEquiv.symm i
  match l[pair.1.val]? with
  | none => false
  | some x => observation x pair.2

theorem slot_at (cap : ℕ) (l : List Obs) (i : Fin cap) (h : i.val < l.length)
    (j : Fin 514) : slots cap l (finProdFinEquiv (i,j)) = observation l[i.val] j := by
  simp only [slots,Equiv.symm_apply_apply,List.getElem?_eq_getElem h]

def chunkWidth (cap : ℕ) := Nat.clog 2 (cap+1) + cap*514

def chunk (cap : ℕ) (l : List Obs) : Word (chunkWidth cap) :=
  Fin.append (number (cap+1) l.length) (slots cap l)

theorem chunk_inj {cap : ℕ} {a b : List Obs} (ha : a.length ≤ cap) (hb : b.length ≤ cap)
    (eq : chunk cap a = chunk cap b) : a = b := by
  obtain ⟨header,body⟩ := separate eq
  have len := number_inj (Nat.lt_succ_of_le ha) (Nat.lt_succ_of_le hb) header
  apply List.ext_getElem len
  intro i hi hj
  apply observation_inj
  funext k
  let j : Fin cap := ⟨i, hi.trans_le ha⟩
  have same := congrFun body (finProdFinEquiv (j,k))
  rw [slot_at _ _ _ hi,slot_at _ _ _ hj] at same
  exact same

def rowCap (rows : ℕ) := 40*rows+1

theorem row_size {rows : ℕ} (xs : Array Fp5Model) (fit : xs.size ≤ rows) :
    (Merkle.rowBytes xs).size ≤ rowCap rows := by
  unfold Merkle.rowBytes rowCap
  dsimp only
  split
  · rw [Merkle.base_length,Array.size_map];omega
  · rw [ByteArray.size_push,Merkle.ext_length,Array.size_map];omega

def rowWidth (rows : ℕ) := Nat.clog 2 (rowCap rows + 1) + rowCap rows*8

def row (rows : ℕ) (xs : Array Fp5Model) : Word (rowWidth rows) :=
  string (rowCap rows) (Merkle.rowBytes xs)

theorem row_inj {rows : ℕ} {xs ys : Array Fp5Model} (hx : xs.size ≤ rows)
    (hy : ys.size ≤ rows) (eq : row rows xs = row rows ys) : xs = ys :=
  Merkle.row_injective (string_inj (row_size _ hx) (row_size _ hy) eq)

def node (l r : Digest64) : Word 1024 := bytes 128 (Merkle.payload (.node l r))

private theorem node_size (l r : Digest64) : (Merkle.payload (.node l r)).size = 128 := by
  rw [Merkle.payload,ByteArray.size_append,Digest64.toBytes_size,Digest64.toBytes_size]

theorem node_inj {l r l' r' : Digest64} (same : node l r = node l' r') :
    l = l' ∧ r = r' := by
  have payload := bytes_inj ((node_size l r).trans (node_size l' r').symm) (node_size l r).le same
  have eq : (Oracle.HashQuery.node l r : Merkle.Query) = .node l' r' := by
    apply Merkle.preimage_injective
    apply Prod.ext
    · rfl
    · exact payload
  cases eq
  exact ⟨rfl,rfl⟩

end Cryptix.CertiAkita.V7.Index
