import CryptixProofs.CertiFRI.Theory.Stark.QuotientHonest
import Cryptix.CertiFRI.P3.Wire

/-!
# The quotient of every circuit of a checked key fits

`Key.check` includes, circuit by circuit, the degree check `Graph.quotientFits`
(`Cryptix/CertiFRI/Stark/QuotientFits.lean`) on every trace height up to `2 ^ twoAdicity`. This file
reads it back:

* `KeyCircuit.quotientFits_of_validate`: a circuit record that passes `KeyCircuit.validate`
  passes the check;
* `Key.quotientFitsOk_of_check`: every circuit of the system of a checked key passes
  `Circuit.quotientFitsOk k` for every `k ≤ twoAdicity`, the hypothesis of the honest quotient
  (`compPoly_eq_vanishing_mul_honestQuotient`).
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI.Stark

/-- A circuit record that passes its checks passes the quotient-fit check. -/
theorem KeyCircuit.quotientFits_of_validate {lb : ℕ} {c : KeyCircuit} {u : ℕ}
    (h : c.validate lb = some u) :
    c.graph.quotientFits c.quotientDegree c.lookupGroupSize twoAdicity = true := by
  by_contra hf
  rw [Bool.not_eq_true] at hf
  have hnone : c.validate lb = none := by
    unfold KeyCircuit.validate
    simp [hf]
  rw [hnone] at h
  cases h

/-- Every element of a list on which a partial map succeeds has an image. -/
theorem isSome_of_mapM {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (us : List β), l.mapM f = some us → ∀ a ∈ l, (f a).isSome
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | x :: l, us, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => rw [hx] at h; cases h
    | some y =>
      rw [hx] at h
      cases hl : l.mapM f with
      | none => simp [hl] at h
      | some vs =>
        rcases List.mem_cons.mp ha with rfl | ha
        · rw [hx]; rfl
        · exact isSome_of_mapM f l vs hl a ha

/-- **Every circuit of the system of a checked key passes the quotient-fit check** on every
trace domain of order `2 ^ k`, `k ≤ twoAdicity`. -/
theorem Key.quotientFitsOk_of_check {k : Key} (hck : k.check = true)
    {sys : System Goldilocks Digest} {m : ℕ} (hs : k.buildSystem m = some sys) {ci : ℕ}
    (hci : ci < sys.circuits.size) {t : ℕ} (ht : t ≤ twoAdicity) :
    (sys.circuits.getD ci default).quotientFitsOk t = true := by
  have hsys : sys.circuits = k.circuits.map KeyCircuit.toCircuit := by
    unfold Key.buildSystem at hs
    split_ifs at hs
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨_, -, rfl⟩ := hs
    rfl
  have hci' : ci < k.circuits.size := by rw [hsys, Array.size_map] at hci; exact hci
  have hget : sys.circuits.getD ci default = (k.circuits[ci]).toCircuit := by
    rw [Array.getD_eq_getD_getElem?, hsys, Array.getElem?_map, Array.getElem?_eq_getElem hci',
      Option.map_some, Option.getD_some]
  rw [hget]
  simp only [Key.check, Bool.and_eq_true] at hck
  obtain ⟨-, hck⟩ := hck
  split at hck
  · cases hck
  · rename_i us hus
    have hsome : (KeyCircuit.validate k.params.logBlowup k.circuits[ci]).isSome := by
      rw [Array.mapM_eq_mapM_toList] at hus
      cases hl : k.circuits.toList.mapM (KeyCircuit.validate k.params.logBlowup) with
      | none => simp [hl] at hus
      | some vs =>
        exact isSome_of_mapM _ _ vs hl _ (Array.getElem_mem_toList hci')
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
    have hf := KeyCircuit.quotientFits_of_validate hu
    simp only [Graph.quotientFits, List.all_eq_true, List.mem_range] at hf
    exact hf t (Nat.lt_succ_of_le ht)

end Cryptix.CertiFRI.P3.Wire
