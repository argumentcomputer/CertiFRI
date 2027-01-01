import CryptixProofs.CertiAkita.DirectExtractTreeTrials

/-!
# A genuine nested family at every positive-mass outcome

The children of the first-fold anchor and of each retained neighbor
all satisfy the selected child check. Descendant calls preserve every
first-edge answer by physical address separation, including the one
that was reprogrammed on the branch leading to this descendant.
The second seed may vary between sibling branches.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Extract.Tree

open Shallow.ShellAdvantage.Shared
open Shallow.ShellJoint (fiber)
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Qrom (measProb sqNorm proj)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (Prover probability)
open scoped Classical


variable {W J K : Type} [Fintype W] (C : Plan W J K) (R : ℕ)
  (D : Test C R) (j : J) (H : Hash)

def ChildOK (u : Branch C j R) : Prop :=
  let childSite := C.second (j,u.1)
  D j H u ∧ count u.2.1 ≤ R ∧ C.pick u.2.2.1 H = some (j,u.1) ∧
    ∀ k : Fin childSite.width,
      let answer := u.2.2.2 k
      let G := Function.update H (childSite.addr k) answer.1
      C.pick answer.2 G = some (j,u.1) ∧
      QuadShell.draw (G (childSite.addr k)) ≠ QuadShell.draw (H (childSite.addr k)) ∧
      (∀ i, i ≠ k → G (childSite.addr i) = H (childSite.addr i)) ∧
      ∀ i, G ((C.first j).addr i) = H ((C.first j).addr i)

theorem checked {u : Branch C j R} (nz : retain C R D j H u ≠ 0) :
    ChildOK C R D j H u := by
  unfold retain at nz
  split at nz
  · next yes =>
    obtain ⟨enough,selected,hits⟩ := support C.prover C.queries (C.second (j,u.1))
      (indexed C.pick (j,u.1)) H u.2.1 u.2.2.1 u.2.2.2 nz
    refine ⟨yes,enough,selected,fun k => ?_⟩
    obtain ⟨same,changed,rest⟩ := hits k
    exact ⟨same,changed,rest,fun i => child_keeps_first C H j _ i k _⟩
  · exact (nz rfl).elim

abbrev Response := Fin (C.first j).width → Digest64 × Branch C j R

abbrev Record (S : ℕ) :=
  Delays (C.first j).width S × Branch C j R × Response C R j

variable {S : ℕ} (t : Record C R j S)

def fresh (i : Fin (C.first j).width) (z : Digest64 × Branch C j R) :=
  let x := (C.first j).addr i
  if QuadShell.draw z.1 = QuadShell.draw (H x) then 0
  else retain C R D j (Function.update H x z.1) z.2 / Fintype.card Digest64

variable [Fintype K]

def mass :=
  if count t.1 ≤ S then
    retain C R D j H t.2.1 *
      ∏ i, (1-neighbor C R D j H i)^(t.1 i).val * fresh C R D j H i (t.2.2 i)
  else 0

theorem nonneg : 0 ≤ mass C R D j H t := by
  unfold mass
  split
  · refine mul_nonneg (retain_nn ..) (Finset.prod_nonneg fun i _ =>
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (neighbor_bounds ..).2) _) ?_)
    unfold fresh
    dsimp only
    split
    · exact le_rfl
    · exact div_nonneg (retain_nn ..) (Nat.cast_nonneg _)
  · exact le_rfl

def Nested :=
  count t.1 ≤ S ∧ ChildOK C R D j H t.2.1 ∧
  ∀ i, let branch := t.2.2 i
       let x := (C.first j).addr i
       let G := Function.update H x branch.1
       QuadShell.draw (G x) ≠ QuadShell.draw (H x) ∧
       (∀ k, k ≠ i → G ((C.first j).addr k) = H ((C.first j).addr k)) ∧
       (∀ q k, G ((C.second q).addr k) = H ((C.second q).addr k)) ∧
       ChildOK C R D j G branch.2

theorem nested (nz : mass C R D j H t ≠ 0) : Nested C R D j H t := by
  unfold mass at nz
  split at nz
  · next cap =>
    refine ⟨cap,checked C R D j H (left_ne_zero_of_mul nz),fun i => ?_⟩
    have successful := right_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp
      (right_ne_zero_of_mul nz) i (Finset.mem_univ i))
    unfold fresh at successful
    dsimp only at successful
    split at successful
    · exact (successful rfl).elim
    · next diff =>
      have good := checked C R D j
        (Function.update H ((C.first j).addr i) (t.2.2 i).1) (u := (t.2.2 i).2)
        (fun eq => successful (by rw [eq,zero_div]))
      exact ⟨by rwa [Function.update_self],fun k ne => untouched _ H i k ne _,
        fun q k => first_keeps_child C H j q i k _,good⟩
  · exact (nz rfl).elim

theorem fresh_sum (i : Fin (C.first j).width) :
    (∑ z, fresh C R D j H i z) = neighbor C R D j H i := by
  rw [Fintype.sum_prod_type,neighbor,avg,Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [fresh]
  split
  · simp only [Finset.sum_const_zero,zero_div]
  · rw [←Finset.sum_div,initial]

theorem law (S : ℕ) :
    familyAt C R D j H S = ∑ r : Record C R j S, mass C R D j H r := by
  rw [familyAt,within,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases ok : count d ≤ S
  · rw [Fintype.sum_prod_type]
    simp only [mass,ite_eq_left ok]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul,←initial]
    unfold timeMass waitMass
    have eq (i : Fin (C.first j).width) :
        (1-neighbor C R D j H i)^(d i).val * neighbor C R D j H i =
          ∑ z, (1-neighbor C R D j H i)^(d i).val * fresh C R D j H i z := by
      rw [←Finset.mul_sum,fresh_sum]
    simp_rw [eq]
    exact congrArg (initial C R D j H * ·)
      (Fintype.prod_sum (κ := fun _ : Fin (C.first j).width =>
        Digest64 × Branch C j R)
        (fun i z => (1-neighbor C R D j H i)^(d i).val * fresh C R D j H i z))
  · simp only [mass,ite_eq_right ok,Finset.sum_const_zero,mul_zero]

end Cryptix.CertiAkita.Direct.Extract.Tree
