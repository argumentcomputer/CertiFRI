import CryptixProofs.CertiAkita.LinkMaskBook

/-!
# Selected start digest and certified chain history

The measured workspace may choose both the initial digest and the
functions constructing the step inputs. On every covered output,
the implication only has to prove a terminal mark when the recorded
history is free of digest clashes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical


variable {M W : Type} {k : ℕ}

theorem selected_records (prev : M → Digest64) (n : ℕ) (test : List M → Row k → Prop)
    (fs : W → Steps M) (start : W → Digest64) (P : W → Oracle M k → Prop)
    (layout : ∀ w, copied prev (fs w)) (size : ∀ w, (fs w).length = n)
    (hit : ∀ w H, P w H →
      let p := book H (fs w) [] (start w)
      ∀ D : DB M k, path prev D p.1 p.2 → ¬ Linked.clash level D →
        test p.1 (fun i => H (.inr (((),p.2),i)))) :
    witnesses (fun w => check (fs w) (start w))
      (fun w T => P w (scalar T)) (bad prev n test) := by
  intro w T accepted D seen
  obtain ⟨line,len,lastHit⟩ :=
    history prev (fs w) (layout w) T D [] (start w) trivial seen
  rw [size,List.length_nil,Nat.add_zero] at len
  by_cases clash : Linked.clash level D
  · exact .inl clash
  · exact .inr ⟨_,_,_,len,line,lastHit,hit w (scalar T) accepted D line clash⟩

theorem selected_bound [Fintype M] [DecidableEq M] [Fintype W]
    (prev : M → Digest64) (n : ℕ) (test : List M → Row k → Prop)
    (fs : W → Steps M) (start : W → Digest64) (P : W → Oracle M k → Prop)
    (A : Prover (Address M k) Digest64 W) (Q : ℕ) {ε : ℝ}
    (positive : 0 ≤ ε) (rare : ∀ ms, ms.length = n → FractionLE (test ms) ε)
    (layout : ∀ w, copied prev (fs w)) (size : ∀ w, (fs w).length = n)
    (hit : ∀ w H, P w H →
      let p := book H (fs w) [] (start w)
      ∀ D : DB M k, path prev D p.1 p.2 → ¬ Linked.clash level D →
        test p.1 (fun i => H (.inr (((),p.2),i)))) :
    probability A xor Q P ≤ price Q (n+1) ε :=
  bound prev n test (fun w => check (fs w) (start w)) P A Q _ positive rare
    (fun w => (size w) ▸ budget (fs w) (start w))
    (selected_records prev n test fs start P layout size hit)

end Cryptix.CertiAkita.Qrom.Chain
