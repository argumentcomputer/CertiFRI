import CryptixProofs.CertiAkita.AirPublic

/-!
# What the pinned public AIR example certifies

The concrete byte verifier fixes a public seed, commitment and range
bus. The quantitative experiment replaces the two challenge domains by
one tagged ideal oracle. It keeps the commitment recomputation exact.
The alternative disclosure term is charged in full.
-/

namespace Cryptix.CertiAkita.OuterAir.Example

open Fp128 OuterGkr OuterGoldilocks
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

theorem inputs (i : Fin 512) : ∃ x y, rows.get i = witness x y := by
  change ∃ x y, (Vector.ofFn (n := 512) (fun i => record i.val))[i.val] = witness x y
  rw [Vector.getElem_ofFn]
  exact ⟨_,_,rfl⟩

theorem native :
    Disclosure.Small (grid rows) ∧ padded (grid rows) = true ∧
    GatesOK 9 (asTrace (grid rows)) :=
  (grid_native_iff _).mpr ⟨rows,rfl,inputs⟩

def modeled (H : Oracle 9) (b : ByteArray) :=
  if b.size != Disclosure.frameSize then false
  else (Fp128.setup? seed).any fun s => Disclosure.verifyWith H s context commitment b

theorem modeled_blake (b : ByteArray) : modeled Key.blake b = verify b := rfl

def Correct (b : ByteArray) : Prop :=
  ∃ s, Fp128.setup? seed = some s ∧ Disclosure.Certified s context commitment b

def Alternate (b : ByteArray) : Prop :=
  ∃ s t, Fp128.setup? seed = some s ∧ Disclosure.decode? (Disclosure.openingBytes b) = some t ∧
    t ≠ grid rows ∧ Fp128.commit s t = commitment

theorem alternate_collision (b : ByteArray) (h : Alternate b)
    (s : Disclosure.Setup) (hs : Fp128.setup? seed = some s)
    (pin : Fp128.commit s (grid rows) = commitment) :
    Disclosure.OtherGrid s (grid rows) b := by
  obtain ⟨u,t,hu,read,ne,cm⟩ := h
  cases Option.some.inj (hs.symm.trans hu)
  exact ⟨t,read,ne,cm.trans pin.symm⟩

theorem reduce (H : Oracle 9) (b : ByteArray) (ok : modeled H b = true) (bad : ¬Correct b) :
    Alternate b ∨ Miss 9 context commitment (asTrace (grid rows)) (Disclosure.prefixBytes b) H := by
  unfold modeled at ok
  split at ok
  · cases ok
  obtain ⟨s,hs,pass⟩ := Option.any_eq_true _ _ |>.mp ok
  obtain ⟨_,req,t,run,_,read,_,cm,eq⟩ := Disclosure.accepted pass
  by_cases same : t = grid rows
  · subst t
    refine Or.inr ⟨?_,req,run,eq⟩
    rintro ⟨_,p,hp,valid⟩
    exact bad ⟨s,hs,grid rows,rows,p,read,cm,rfl,inputs,hp,valid⟩
  · exact Or.inl ⟨s,t,hs,read,same,cm⟩

noncomputable section

variable {W : Type} [Fintype W] (stdin : W → ByteArray)
  (A : Qrom.Prover (Key 9) Digest64 W) (Q : ℕ)

/-- Pinned joint error, with no assertion of commitment binding. -/
theorem pinned_bound :
    Qrom.probability A Qrom.xor Q (fun w H =>
      modeled H (stdin w) = true ∧ ¬Correct (stdin w)) ≤
    Qrom.probability A Qrom.xor Q (fun w H =>
      modeled H (stdin w) = true ∧ Alternate (stdin w)) +
      (((Q+84 : ℕ) : ℝ) / 2^128)^2 / 8 := by
  refine le_trans ?_ (add_le_add le_rfl (miss_bound_128 9 context commitment
    (asTrace (grid rows)) (fun w => Disclosure.prefixBytes (stdin w)) A Q))
  apply Qrom.probability_split
  rintro w H ⟨pass,bad⟩
  exact (reduce H _ pass bad).imp_left (fun other => ⟨pass,other⟩)

theorem pinned_bound_64 (limit : Q+84 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      modeled H (stdin w) = true ∧ ¬Correct (stdin w)) ≤
    Qrom.probability A Qrom.xor Q (fun w H =>
      modeled H (stdin w) = true ∧ Alternate (stdin w)) + 1 / 2^131 := by
  have h : ((Q+84 : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast limit
  refine (pinned_bound stdin A Q).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 / 8 := by gcongr
    _ = _ := by norm_num

end

end Cryptix.CertiAkita.OuterAir.Example
