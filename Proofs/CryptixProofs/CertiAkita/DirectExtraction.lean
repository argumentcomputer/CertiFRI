import CryptixProofs.CertiAkita.TerminalByteBound
import CryptixProofs.CertiAkita.ReferenceGuarantee

/-!
# Recovery on the existing opening bytes

This path performs no additional oracle queries. The restriction
`verifySolved` rejects when the public linear solve or a coefficient
check fails. Its soundness theorem concerns the particular table
returned by the executable, not an existentially chosen table.
-/

noncomputable section

namespace Cryptix.CertiAkita.TerminalBatch

open TerminalExtract (WeakOpening determinant)
open scoped Classical

variable {q : ℕ} [NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ)
  (f : Qrom.Frame q) (a : Opening q)

/-- No change to the original parser or nonce policy. Under the stated
unit condition failure on accepted bytes is exactly the absence of a
weak terminal opening. -/
theorem direct_iff (hq : Nat.Prime q) (odd : 2 < q)
    (enc : Wire.encodeOpening p o a = some f.bytes)
    (ok : p.verifyOpening o f.commitment f.point f.value a = true)
    (unit : ∃ u : R q, u * determinant (atOpening p o f a) = ⟨1,0⟩) :
    verifySolved p o f.commitment f.point f.value f.bytes = true ↔
      ∃ w, WeakOpening (atOpening p o f a) w := by
  rw [solved_iff]
  constructor
  · rintro ⟨b,hb,_,someResult⟩
    obtain rfl := Option.some.inj ((Wire.decode_encode_opening _ _ _ _ hb).symm.trans
      (Wire.decode_encode_opening _ _ _ _ enc))
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp someResult
    exact ⟨w,TerminalExtract.autoSolve_sound _ hw⟩
  · exact fun h => ⟨a,enc,ok,TerminalExtract.autoSolve_complete _ hq odd unit h⟩

end Cryptix.CertiAkita.TerminalBatch

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open TerminalBatch (extractBytes? verifySolved Result)
open scoped Classical

variable {q : ℕ} [NeZero q] (p : Params q) (tries : ℕ)
  {W : Type} (frame : W → Qrom.Frame q)

def extracted (f : Qrom.Frame q) (H : Key p tries → Word) :=
  extractBytes? p ((plan p tries).oracle H) f.commitment f.point f.value f.bytes

/-- Every successful output belongs to the exact nonce-prefixed disclosure
in this frame. Its statement is determined by this frame and oracle. -/
theorem extracted_authentic (f : Qrom.Frame q) (H : Key p tries → Word)
    {result : Result q} (h : extracted p tries f H = some result) :
    Wire.verifyOpeningBytes p ((plan p tries).oracle H) f.commitment f.point f.value f.bytes =
      true ∧ ∃ a, Wire.encodeOpening p ((plan p tries).oracle H) a = some f.bytes ∧
        authentic p tries f a H result.2.table := by
  obtain ⟨ok,weak,a,enc,eq⟩ :=
    TerminalBatch.extract_sound p ((plan p tries).oracle H) f.commitment f.point f.value h
  obtain ⟨st,w⟩ := result
  change terminalStatement p tries H f.commitment f.point f.value a = st at eq
  subst st
  exact ⟨ok,a,enc,w,weak,rfl⟩

def wrongTable (out : W) (H : Key p tries → Word) :=
  let f := frame out
  ∃ result, extracted p tries f H = some result ∧
    ∃ a, Wire.encodeOpening p ((plan p tries).oracle H) a = some f.bytes ∧
      ¬Algebraic p f a.proof (CoinsAt p tries H f a) result.2.table

def solverConflict (out : W) (H : Key p tries → Word) :=
  (extracted p tries (frame out) H).isSome = true ∧
    onAccept p tries frame (fun _ a _ => ambiguous p (rows p a.proof.images)) out H

theorem wrong_table_split (out : W) (H : Key p tries → Word) (h : wrongTable p tries frame out H) :
    solverConflict p tries frame out H ∨
    onAccept p tries frame (mismatch p tries (chosen p)) out H := by
  obtain ⟨result,hr,a,enc,wrong⟩ := h
  obtain ⟨ok,b,hb,auth⟩ := extracted_authentic p tries _ _ hr
  have eq := Option.some.inj ((Wire.decode_encode_opening _ _ _ _ hb).symm.trans
    (Wire.decode_encode_opening _ _ _ _ enc))
  subst b
  by_cases amb : ambiguous p (rows p a.proof.images)
  · exact Or.inl ⟨Option.isSome_iff_exists.mpr ⟨_,hr⟩,ok,a,enc,amb⟩
  obtain ⟨cert,carry⟩ := of_authentic p tries H _ a (verified p tries frame out H a ok enc) auth
  refine Or.inr ⟨ok,a,enc,?_⟩
  unfold mismatch
  dsimp only
  rw [chosen_eq p _ cert amb]
  exact ⟨cert,carry,wrong⟩

/-- The extracted table has all rows and digit predicates except for
the algebraic loss and ambiguity on successfully solved frames. -/
theorem direct_bound [Fintype W] (prime : Nat.Prime q)
    (A : Qrom.Prover (Key p tries) Word W) (op : Word → Equiv.Perm Word)
    (hop : ∀ u, op u (0,0) = u) (x₀ : Key p tries) (Q : ℕ) :
    Qrom.probability A op Q (wrongTable p tries frame) ≤
      Qrom.probability A op Q (solverConflict p tries frame) + algebraicError p Q :=
  (Qrom.probability_split A op Q _ _ _ (wrong_table_split p tries frame)).trans
    (add_le_add le_rfl (mismatch_bound p tries frame prime A op hop x₀ Q (chosen p)))

namespace Example

/-- The fixed separating setup eliminates even the ambiguity residual. -/
theorem direct_example {S : Type} [Fintype S] (frame : S → Qrom.Frame modulus)
    (A : Qrom.Prover (Key params 1) Word S) (Q : ℕ) :
    Qrom.probability A op Q (wrongTable params 1 frame) ≤ algebraicError params Q := by
  refine linked_bound params 1 frame _ (prefixTest params 1 (chosen params))
    (prefix_rate params 1 prime _) (by positivity) ?_ A op blank initialKey Q
  intro w H h
  rcases wrong_table_split params 1 frame w H h with bad | miss
  · obtain ⟨_,_,a,_,amb⟩ := bad
    exact (unique_images _ amb).elim
  · exact mismatch_marked params 1 frame _ w H miss

end Example
end Cryptix.CertiAkita.OracleReplay.Tagged
