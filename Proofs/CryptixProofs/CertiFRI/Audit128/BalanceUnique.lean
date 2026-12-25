import CryptixProofs.CertiFRI.Theory.Stark.BalanceLiftUnique

/-!
# Uniqueness of integer lifts of multiplicities

Statement locks and axiom pins for `Theory/Stark/BalanceLiftUnique.lean`: two integer lifts of
the same multiplicities are equal when their weights add up to less than the characteristic,
in particular when each is within `W` and `2 * W < p` (`intLift_eq_of_two_mul_lt`); the bound
`W < p` of the balance theorems alone does not make a lift unique (`intLift_not_unique_of_odd`,
and its instance in the Goldilocks field, `intLift_not_unique_goldilocks`). The definition
`IntLift` is locked with them, since the uniqueness lemmas are read against it.

Every pinned constant depends on at most `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: @Stark.Model.intCast_inj_of_natAbs_add_lt : ∀ {K : Type u_1} [inst : Ring K] {p : ℕ} [CharP K p] {a b : ℤ},
  ↑a = ↑b → a.natAbs + b.natAbs < p → a = b
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Model.intCast_inj_of_natAbs_add_lt

/--
info: 'Cryptix.CertiFRI.Stark.Model.intCast_inj_of_natAbs_add_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.intCast_inj_of_natAbs_add_lt

/--
info: @Stark.Model.intLift_eq_of_map_eq : ∀ {K : Type u_1} {α : Type u_2} [inst : Ring K] {p : ℕ} [CharP K p]
  {zs zs' : List (ℤ × α)},
  List.map (fun it => (↑it.1, it.2)) zs = List.map (fun it => (↑it.1, it.2)) zs' →
    (List.map (fun it => it.1.natAbs) zs).sum + (List.map (fun it => it.1.natAbs) zs').sum < p → zs = zs'
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Model.intLift_eq_of_map_eq

/--
info: 'Cryptix.CertiFRI.Stark.Model.intLift_eq_of_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_eq_of_map_eq

/--
info: @Stark.Model.intLift_eq_of_two_mul_lt : ∀ {K : Type u_1} {α : Type u_2} [inst : Ring K] {p : ℕ} [CharP K p]
  {zs zs' : List (ℤ × α)} {W : ℕ},
  List.map (fun it => (↑it.1, it.2)) zs = List.map (fun it => (↑it.1, it.2)) zs' →
    (List.map (fun it => it.1.natAbs) zs).sum ≤ W →
      (List.map (fun it => it.1.natAbs) zs').sum ≤ W → 2 * W < p → zs = zs'
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Model.intLift_eq_of_two_mul_lt

/--
info: 'Cryptix.CertiFRI.Stark.Model.intLift_eq_of_two_mul_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_eq_of_two_mul_lt

/--
info: @Stark.Model.intLift_not_unique_of_odd : ∀ {K : Type u_1} {α : Type u_2} [inst : Ring K] {p : ℕ} [CharP K p],
  p % 2 = 1 →
    ∀ (a : α),
      have zs := [(↑((p - 1) / 2), a)];
      have zs' := [(-↑((p + 1) / 2), a)];
      List.map (fun it => (↑it.1, it.2)) zs = List.map (fun it => (↑it.1, it.2)) zs' ∧
        (List.map (fun it => it.1.natAbs) zs).sum ≤ (p + 1) / 2 ∧
          (List.map (fun it => it.1.natAbs) zs').sum ≤ (p + 1) / 2 ∧ zs ≠ zs'
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Model.intLift_not_unique_of_odd

/--
info: 'Cryptix.CertiFRI.Stark.Model.intLift_not_unique_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_not_unique_of_odd

/--
info: @Stark.Model.intLift_not_unique_goldilocks : ∀ {α : Type u_1} (a : α),
  ∃ zs zs',
    List.map (fun it => (↑it.1, it.2)) zs = List.map (fun it => (↑it.1, it.2)) zs' ∧
      (List.map (fun it => it.1.natAbs) zs).sum ≤ (18446744069414584321 + 1) / 2 ∧
        (List.map (fun it => it.1.natAbs) zs').sum ≤ (18446744069414584321 + 1) / 2 ∧
          (18446744069414584321 + 1) / 2 < 18446744069414584321 ∧ zs ≠ zs'
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Model.intLift_not_unique_goldilocks

/--
info: 'Cryptix.CertiFRI.Stark.Model.intLift_not_unique_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_not_unique_goldilocks

/--
info: def Cryptix.CertiFRI.Stark.Model.IntLift.{u_1, u_2} : {K : Type u_1} →
  {α : Type u_2} → [Ring K] → List (K × α) → ℕ → Prop :=
fun {K} {α} [Ring K] items W =>
  ∃ zs, List.map (fun it => (↑it.1, it.2)) zs = items ∧ (List.map (fun it => it.1.natAbs) zs).sum ≤ W
-/
#guard_msgs in
#print Cryptix.CertiFRI.Stark.Model.IntLift

/--
info: 'Cryptix.CertiFRI.Stark.Model.IntLift' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.IntLift

end Cryptix.CertiFRI.Audit128
