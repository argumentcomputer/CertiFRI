import CryptixProofs.CertiAkita.ShellMatrixBytes

/-!
# Client theorem for the byte-level matrix equality experiment

The bounds quantify over fresh finite quantum experiments. The concrete
part identifies the statement, message and query program on each byte
input. It says nothing about other parts of a PCS verifier.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes

open Cryptix.CertiBlake2b (Digest64)
open OuterAir.Paired
open scoped Classical

variable (p : Plan) (cap : ℕ) (level : ShellMessage.Level p) (expected : Public.Statement)
  (tables : Family p (ShellMessage.bounded p cap))

attribute [local instance] labelsDecidable

def Security :=
  (∀ input, (verifier p cap level expected tables input).run
    (ShellMessage.concrete p (ShellMessage.bounded p cap)) =
      verify p cap level expected tables input) ∧
  (∀ input, language p cap level expected tables input →
    ∀ G, (verifier p cap level expected tables input).run G = true) ∧
  ∀ (W : Type) [Fintype W] (frame : W → ByteArray)
    (A : Qrom.Prover (Domain p cap) Digest64 W) (Q Nv : ℕ),
    (∀ w m, authorized? p cap level expected (frame w) = some m → (tables m).count + 1 ≤ Nv) →
    Q+Nv+1 ≤ 2^64 →
    (∀ w, (verifier p cap level expected tables (frame w)).QueryBound Nv) ∧
    Qrom.probability A Qrom.xor Q (fun w G => failure p cap level expected tables (frame w) G) ≤
      17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 ∧
    17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 ≤ 1/2^131

theorem security : Security p cap level expected tables := by
  refine ⟨deployed p cap level expected tables,?_,?_⟩
  · intro input good G
    rw [replay]
    exact complete p cap level expected tables good G
  · intro W _ frame A Q Nv budget range
    refine ⟨fun w => cost p cap level expected tables (frame w) (budget w),
      sound p cap level expected tables frame A Q Nv budget range,?_⟩
    have h : ((Q+Nv+1:ℕ):ℝ) ≤ 2^64 := by exact_mod_cast range
    calc
      _ ≤ 17/256 * ((2:ℝ)^64/2^128)^2 := by gcongr
      _ ≤ _ := by norm_num

theorem sound_ep1 (bs : ByteArray) (ok : verify p cap level expected tables bs = true) :
    bs.size ≤ 384+cap ∧
    (∃ m : Label p cap, m.1 = level ∧ m.2.1 = expected ∧
      ShellMessage.parentInput p (ShellMessage.bounded p cap) m 0 = bs ∧
      folded p cap tables m (ShellMessage.concrete p (ShellMessage.bounded p cap)) = true) ∧
    Security p cap level expected tables := by
  unfold verify verifyWith at ok
  rw [Option.any_eq_true] at ok
  obtain ⟨m,read,passed⟩ := ok
  obtain ⟨lev,st,id⟩ := (authorized_iff ..).mp read
  refine ⟨?_,⟨m,lev,st,id,passed⟩,security ..⟩
  rw [← id]
  exact ShellMessage.parent_bound ..

end Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes
