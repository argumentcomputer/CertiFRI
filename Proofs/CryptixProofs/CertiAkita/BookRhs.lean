import Cryptix.CertiAkita.BookRhs

/-!
# Stage 2 starting terms as a full relation-row dot product

Rows of zeros can have different physical widths. They affect the
addresses of later rows even though their evaluations vanish. The
explicit matrix formula puts the scalar claim just after all physical
rows and restarts the sequence of alpha powers within each row.
-/

namespace Cryptix.CertiAkita.BookRhs

open BookWire (Profile)
open Fp128 (F)

theorem level_count (p : Profile) :
    (layouts p).size + 1 = (BookWire.levels p).length := by
  cases p <;> rfl

/-- There is room for the final scalar address and no smaller Boolean
address space would suffice. -/
theorem row_bits {p : Profile} {i : Nat} {l : Layout} (h : (layouts p)[i]? = some l) :
    2^(l.rowBits - 1) ≤ l.scalarRow ∧ l.scalarRow < 2^l.rowBits := by
  have fit : (layouts p).all (fun r =>
      decide (2^(r.rowBits - 1) ≤ r.scalarRow ∧ r.scalarRow < 2^r.rowBits)) = true := by
    cases p <;> decide +kernel
  exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp fit _ (Array.mem_of_getElem? h))

theorem Layout.flatten (l : Layout) (cm h₂ : Array F) :
    (l.rows cm h₂).flatten = cm.toList ++ h₂.toList := by
  cases l <;> simp only [rows,List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [← List.append_assoc,List.take_append_drop]

theorem Layout.widths (l : Layout) (cm h₂ : Array F)
    (hc : cm.size = l.cmRows * l.width) (hh : h₂.size = l.width) :
    ∀ r ∈ l.rows cm h₂, r.length = l.width := by
  cases l <;> simp_all [rows,width,cmRows]

theorem Layout.last (l : Layout) (cm h₂ : Array F) :
    l.first + (l.rows cm h₂).length = l.scalarRow := by
  cases l <;> rfl

theorem weight_eq (tau1 : Array F) (row : Nat) :
    weight tau1 row = (tau1.toList.zipIdx.map fun x =>
      if row.testBit x.2 then x.1 else 1 - x.1).prod := by
  rw [List.prod_eq_foldl,List.foldl_map]
  rfl

def dot (alpha : F) (cs : List F) : F :=
  (cs.zipIdx.map (fun x => alpha ^ x.2 * x.1)).sum

private theorem distribute {q : Nat} (x y z : Fin q) :
    x * (y + z) = x * y + x * z := by
  apply Fin.ext
  simp only [Fin.val_mul,Fin.val_add,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mul_add]

theorem eval_eq_dot (alpha : F) (cs : List F) : BookSum.eval alpha cs = dot alpha cs := by
  have aux (xs : List F) (n : Nat) : alpha^n * BookSum.eval alpha xs =
      ((xs.zipIdx n).map (fun x => alpha ^ x.2 * x.1)).sum := by
    induction xs generalizing n with
    | nil => simp [BookSum.eval,Fin.mul_zero]
    | cons c xs ih =>
      rw [BookSum.eval,distribute,← Fin.mul_assoc,← Fin.pow_succ,ih,
        List.zipIdx_cons,List.map_cons,List.sum_cons]
  simpa only [Fin.pow_zero,Fin.one_mul,dot] using aux cs 0

def matrix (alpha : F) (tau1 : Array F) (rs : List (List F)) : F :=
  (rs.zipIdx.map (fun x => weight tau1 x.2 * dot alpha x.1)).sum

theorem matrix_eq (alpha : F) (tau1 : Array F) (rs : List (List F)) :
    matrix alpha tau1 rs = relation alpha tau1 0 rs := by
  have aux (i : Nat) :
      ((rs.zipIdx i).map (fun x => weight tau1 x.2 * dot alpha x.1)).sum =
        relation alpha tau1 i rs := by
    induction rs generalizing i with
    | nil => rfl
    | cons r rs ih =>
      rw [List.zipIdx_cons,List.map_cons,List.sum_cons,ih,relation,eval_eq_dot]
  exact aux 0

private theorem zeros (alpha : F) (xs : List F) (hz : ∀ x ∈ xs, x = 0) :
    BookSum.eval alpha xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [BookSum.eval,hz x (by simp),ih (fun y hy => hz _ (List.mem_cons_of_mem _ hy)),
      Fin.mul_zero,Fin.zero_add]

private theorem skip (alpha : F) (tau1 : Array F) (pad rs : List (List F)) (i : Nat)
    (hz : ∀ r ∈ pad, ∀ x ∈ r, x = 0) :
    relation alpha tau1 i (pad ++ rs) = relation alpha tau1 (i + pad.length) rs := by
  induction pad generalizing i with
  | nil => rfl
  | cons r pad ih =>
    rw [List.cons_append,relation,zeros alpha r (hz r (by simp)),Fin.mul_zero,Fin.zero_add,
      ih _ (fun s hs => hz _ (List.mem_cons_of_mem _ hs)),List.length_cons,
      show i + 1 + pad.length = i + (pad.length + 1) by omega]

/-- The sparse evaluator agrees with the dense relation including any
correctly numbered prefix of zero rows. The opening occupies its own
index, outside the physical matrix. -/
theorem compute_matrix (l : Layout) (cm h₂ : Array F) (opening alpha : F)
    (tau1 : Array F) (pad : List (List F)) (count : pad.length = l.first)
    (hz : ∀ r ∈ pad, ∀ x ∈ r, x = 0) :
    compute l cm h₂ opening alpha tau1 =
      ⟨matrix alpha tau1 (pad ++ l.rows cm h₂),
        weight tau1 (pad ++ l.rows cm h₂).length * opening⟩ := by
  rw [matrix_eq,skip _ _ _ _ _ hz,List.length_append,count,Nat.zero_add,l.last]
  rfl

def rootFirst : Profile → Nat
  | .nv32 | .nv30 => 9
  | .nv28 => 13

/-- Specialization to the two direct packing roots. The three row
indices are 9,10,11 for nv=30/32 and 13,14,15 for nv=28. -/
theorem root?_iff (p : Profile) (cm h₂ : Array F) (opening alpha : F)
    (tau1 : Array F) (out : Claims) :
    root? p cm h₂ opening alpha tau1 = some out ↔
      cm.size = 16 ∧ h₂.size = 16 ∧ tau1.size = 4 ∧
      out = ⟨weight tau1 (rootFirst p) * dot alpha cm.toList +
              weight tau1 (rootFirst p + 1) * dot alpha h₂.toList,
            weight tau1 (rootFirst p + 2) * opening⟩ := by
  let l := Layout.compressed 1 (if p = .nv28 then 8 else 4)
  have head : (layouts p)[0]? = some l := by cases p <;> rfl
  have first : l.first = rootFirst p := by cases p <;> rfl
  have eq : compute l cm h₂ opening alpha tau1 =
      ⟨weight tau1 (rootFirst p) * dot alpha cm.toList +
          weight tau1 (rootFirst p + 1) * dot alpha h₂.toList,
        weight tau1 (rootFirst p + 2) * opening⟩ := by
    rw [compute,Layout.scalarRow,first,show l.rows cm h₂ = [cm.toList,h₂.toList] from rfl,
      relation,relation,relation,Fin.add_zero,eval_eq_dot,eval_eq_dot]
    rfl
  rw [root?,level?_iff,head]
  constructor
  · rintro ⟨a,h,cmSize,hSize,tauSize,result⟩
    cases Option.some.inj h
    exact ⟨cmSize,hSize,tauSize,result.trans eq⟩
  · rintro ⟨cmSize,hSize,tauSize,result⟩
    exact ⟨l,rfl,cmSize,hSize,tauSize,result.trans eq.symm⟩

end Cryptix.CertiAkita.BookRhs
