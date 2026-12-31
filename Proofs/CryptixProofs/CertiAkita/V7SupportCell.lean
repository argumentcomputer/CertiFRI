import CryptixProofs.CertiAkita.V7Index

/-!
# An explicit 320-bit cell for single-digest sponge chunks

A quintic scalar uses the five canonical little-endian 64-bit words
of the executable representation. Two values excluded from its first
coordinate identify base scalars and references to a single shared
digest. The marker words occur only in the logical address register.
-/

namespace Cryptix.CertiAkita.V7.Support

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec
open Meter (Word)
open Index (Obs)

def fields : Obs → Fin 5 → UInt64
  | .base x => ![0xFFFFFFFF00000001,x.val,0,0,0]
  | .ext x => ![x.c0.val,x.c1.val,x.c2.val,x.c3.val,x.c4.val]
  | .digest _ => ![0xFFFFFFFF00000002,0,0,0,0]

def cell (x : Obs) : Word 320 := fun i =>
  let p : Fin 5 × Fin 64 := finProdFinEquiv.symm i
  (fields x p.1).toBitVec.getLsbD p.2.val

theorem cell_bit (x : Obs) (i : Fin 5) (k : Fin 64) :
    cell x (finProdFinEquiv (i,k)) = (fields x i).toBitVec.getLsbD k.val := by
  simp only [cell,Equiv.symm_apply_apply]

theorem cell_fields {x y : Obs} (eq : cell x = cell y) :
    fields x = fields y := by
  funext i
  apply UInt64.toBitVec_injective
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := congrFun eq (finProdFinEquiv ((i,⟨j,hj⟩) : Fin 5 × Fin 64))
  rw [cell_bit,cell_bit] at h
  exact h

def resolve (d : Digest64) : Obs → Obs
  | .digest _ => .digest d
  | x => x

private theorem first_base (x : GoldilocksExt5) :
    fields (.ext x) 0 ≠ 0xFFFFFFFF00000001 :=
  fun eq => (Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp x.c0.canonical))
    (congrArg UInt64.toNat eq)

private theorem first_reference (x : GoldilocksExt5) :
    fields (.ext x) 0 ≠ 0xFFFFFFFF00000002 :=
  fun eq => (Nat.ne_of_lt (Nat.lt_trans (UInt64.lt_iff_toNat_lt.mp x.c0.canonical)
    (show (0xFFFFFFFF00000001 : UInt64).toNat < (0xFFFFFFFF00000002 : UInt64).toNat by decide)))
      (congrArg UInt64.toNat eq)

theorem resolve_eq (d : Digest64) {x y : Obs} (eq : cell x = cell y) :
    resolve d x = resolve d y := by
  have h := cell_fields eq
  have a := congrFun h 0
  cases x with
  | base x =>
    cases y with
    | base y => exact congrArg Observation.base (Goldilocks.ext (congrFun h 1))
    | ext y => exact False.elim (first_base y a.symm)
    | digest y =>
      exact False.elim ((by decide : (0xFFFFFFFF00000001 : UInt64) ≠ 0xFFFFFFFF00000002) a)
  | ext x =>
    cases y with
    | base y => exact False.elim (first_base x a)
    | ext y =>
      cases x
      cases y
      apply congrArg Observation.ext
      rw [GoldilocksExt5.mk.injEq]
      exact ⟨Goldilocks.ext a,Goldilocks.ext (congrFun h 1),Goldilocks.ext (congrFun h 2),
        Goldilocks.ext (congrFun h 3),Goldilocks.ext (congrFun h 4)⟩
    | digest y => exact False.elim (first_reference x a)
  | digest x =>
    cases y with
    | base y =>
      exact False.elim ((by decide : (0xFFFFFFFF00000002 : UInt64) ≠ 0xFFFFFFFF00000001) a)
    | ext y => exact False.elim (first_reference y a.symm)
    | digest y => rfl

def shared (l : List Obs) := (digestsIn l).headD default

theorem recover {l : List Obs} (short : (digestsIn l).length ≤ 1) {x : Obs}
    (mem : x ∈ l) : resolve (shared l) x = x := by
  cases x with
  | base => rfl
  | ext => rfl
  | digest d =>
    have h : d ∈ digestsIn l := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
    unfold shared
    generalize digestsIn l = ds at short h ⊢
    cases ds with
    | nil => cases h
    | cons x xs =>
      have rest : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using short)
      subst xs
      rw [List.mem_singleton] at h
      rw [h]
      rfl

def slots (cap : ℕ) (l : List Obs) : Word (cap*320) := fun i =>
  let p : Fin cap × Fin 320 := finProdFinEquiv.symm i
  match l[p.1.val]? with
  | some x => cell x p.2
  | none => false

theorem slot_at (cap : ℕ) (l : List Obs) (i : Fin cap) (h : i.val < l.length)
    (j : Fin 320) : slots cap l (finProdFinEquiv (i,j)) = cell l[i.val] j := by
  simp only [slots,Equiv.symm_apply_apply,List.getElem?_eq_getElem h]

def dataWidth (cap : ℕ) := Nat.clog 2 (cap+1) + (512 + cap*320)

def data (cap : ℕ) (l : List Obs) : Word (dataWidth cap) :=
  Fin.append (Index.number (cap+1) l.length)
    (Fin.append (Index.digest (shared l)) (slots cap l))

theorem data_inj {cap : ℕ} {a b : List Obs} (ha : a.length ≤ cap) (hb : b.length ≤ cap)
    (sa : (digestsIn a).length ≤ 1) (sb : (digestsIn b).length ≤ 1)
    (eq : data cap a = data cap b) : a = b := by
  obtain ⟨n,rest⟩ := Index.separate eq
  obtain ⟨digest,cells⟩ := Index.separate rest
  have same := Index.digest_inj digest
  apply List.ext_getElem (Index.number_inj (Nat.lt_succ_of_le ha) (Nat.lt_succ_of_le hb) n)
  intro i hi hj
  have sealed : cell a[i] = cell b[i] := by
    funext k
    let j : Fin cap := ⟨i,hi.trans_le ha⟩
    have equal := congrFun cells (finProdFinEquiv (j,k))
    rw [slot_at _ _ _ hi,slot_at _ _ _ hj] at equal
    exact equal
  have eq := resolve_eq (shared a) sealed
  rwa [recover sa (List.getElem_mem _),same,recover sb (List.getElem_mem _)] at eq

end Cryptix.CertiAkita.V7.Support
