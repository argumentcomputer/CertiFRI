import CryptixProofs.CertiAkita.ShellTicketLane
import CryptixProofs.CertiAkita.ShellReadout

/-!
# From final packets to checked shell blocks

Each transcript site has a fixed matrix and public images. The selected
coordinate must be live in that site's vector. Shapes, images and strides
may all differ by site. The verifier may impose further tests. The
recovered event requires the actual packed extractor to return a block
and its image to equal the indicated public image.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellTicket

open Fp128 Fp128.UnitShell Quantum.DistinctProbe
open Fp128.UnitShell.Recover (Columns)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

structure Rows (u : Profile) where
  m : ℕ
  h : ℕ
  n : ℕ
  r : ℕ
  fit : m ≤ 2^64
  positive : 0 < h
  A : RingMatrix q (h*u.d) r n
  images : Vector (Columns u h r) m

abbrev Rows.Value {u : Profile} (s : Rows u) := Columns u s.h s.n

instance valueFintype {u : Profile} (s : Rows u) : Fintype s.Value :=
  Fintype.ofInjective Recover.read Recover.read_injective

variable {B W : Type} (p : Plan) (rows : ∀ v, Rows (atSite p v))
  (choose : B → Lane p) (P : B → Oracle p → Prop)
  (value : ∀ x : Lane p, B → (rows x.1).Value)

def checks (x : Lane p) (G : Oracle p) (z : (rows x.1).Value) :=
  let s := rows x.1
  x.2.val < s.m ∧ Recover.check (atSite p x.1) s.h s.A s.images (window p G x.1 s.fit) z = true

def checked (b : B) (G : Oracle p) :=
  P b G ∧ checks p rows (choose b) G (value (choose b) b)

def returns (H : Table p) (x : Lane p) (d e : Digest64) (a b : (rows x.1).Value) :=
  let s := rows x.1
  ∃ i : Fin s.m, Fin.castLE s.fit i = x.2 ∧
    ∃ y, Recover.extract? (atSite p x.1) s.h s.A s.images i
      (window p (refresh p H x d) x.1 s.fit)
      (window p (refresh p H x e) x.1 s.fit) a b = some y ∧
      Recover.image s.A y = s.images.get i

attribute [local irreducible] Recover.extract? Recover.check Recover.image slot

theorem returned (H : Table p) (x : Lane p) (d e : Digest64) (a b : (rows x.1).Value)
    (diff : slot (atSite p x.1) d ≠ slot (atSite p x.1) e)
    (left : checks p rows x (refresh p H x d) a)
    (right : checks p rows x (refresh p H x e) b) :
    returns p rows H x d e a b := by
  rcases x with ⟨v,j⟩
  let i : Fin (rows v).m := ⟨j.val,left.1⟩
  refine ⟨i,rfl,_,recover p H v (rows v).fit i d e (rows v).positive diff left.2 right.2⟩

theorem pass_checks (H : Table p) (x : Lane p) (d : Digest64) (a : (rows x.1).Value)
    (ha : ∃ b, pass p choose (checked p rows choose P value) H x d b ∧ value x b = a) :
    checks p rows x (refresh p H x d) a := by
  obtain ⟨b,⟨rfl,_,h⟩,rfl⟩ := ha
  exact h

variable [Fintype W]

def extracted : Statistic p B W := fun H x U ψ =>
  let V := pass p choose (checked p rows choose P value) H x
  both fun d e =>
    if slot (atSite p x.1) d = slot (atSite p x.1) e then 0 else
    ∑ a, ∑ b, if returns p rows H x d e a b then
      ‖pair U V (fun _ => value x) d e ψ a b‖^2 else 0

theorem extracted_eq :
    extracted (W := W) p rows choose P value =
      answers p choose (checked p rows choose P value) value := by
  funext H x U ψ
  unfold extracted answers recorded
  apply congrArg both
  funext d e
  by_cases eq : slot (atSite p x.1) d = slot (atSite p x.1) e
  · rw [ite_eq_left eq,ite_eq_left eq]
  rw [ite_eq_right eq,ite_eq_right eq,two]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split
  · rfl
  · next no =>
      let V := pass p choose (checked p rows choose P value) H x
      have hz : pair U V (fun _ => value x) d e ψ a b = 0 := by
        by_contra nz
        obtain ⟨hl,hr⟩ := pair_witness _ _ _ nz
        exact no (returned p rows H x d e a b eq (pass_checks p rows choose P value H x d a hl)
          (pass_checks p rows choose P value H x e b hr))
      rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

variable (packet : W → B) (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)

/-- The two accepting packets may differ off the selected responses. -/
theorem fs_to_block :
    let V := checked p rows choose P value
    let a := Qrom.probability A Qrom.xor Q (event p packet V)
    let extractedBlock := mean p packet choose A Q (extracted p rows choose P value)
    let readout := mean p packet choose A Q (disturbance p choose V value)
    (max 0 (a - factor Q * rate))^3 ≤ (factor Q)^3 * (extractedBlock + readout) := by
  dsimp only
  rw [extracted_eq]
  exact answers_bound ..

theorem fs_to_block_comparison (source : ∀ v : Lane p, Oracle p → (rows v.1).Value) :
    let V := checked p rows choose P value
    let a := Qrom.probability A Qrom.xor Q (event p packet V)
    let bad := event p packet (differs p choose V value source)
    let extractedBlock := mean p packet choose A Q (extracted p rows choose P value)
    (max 0 (a - Qrom.probability A Qrom.xor Q bad - factor Q * rate))^3 ≤
      (factor Q)^3 * extractedBlock := by
  dsimp only
  rw [extracted_eq]
  exact comparison_bound ..

end Cryptix.CertiAkita.Shallow.ShellTicket
