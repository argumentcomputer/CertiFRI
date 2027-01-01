import CryptixProofs.CertiAkita.DirectFoldPlanes

/-!
# The physical addresses of both decoded opening images

Each first-edge digit combines four adjacent nibbles. The second
edge stores each digit directly. The bounds for all three profiles
keep both real and imaginary planes entirely inside the main prefix.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims)
open Reduction.Projection (scalar ones)
open DigitCheck (Shape shape)

def decoded₁ (a : Profile) (u : Array F) : MLE.Partial a :=
  fun b j => unpack 8 (96*a.width) (powers (scalar 65536) 8)
    (fun r t => signed u (r*256+t.val)) b.val j

def decoded₂ (a : Profile) (u : Array F) : Previous a :=
  fun b j => unpack 32 (5*1024*4) (powers (scalar 16) 32)
    (fun r t => cell u (r*256+t.val)) b.val j

theorem component_agrees (d i : ℕ) (rad : Array E) {x y : Panel} (j : Fin 256)
    (ok : ∀ r, i ≤ r → r < i+d → x r j = y r j) :
    component d rad x i j = component d rad y i j := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ok (i+k.val) (by omega) (by omega)]

theorem unpack_agrees (d start : ℕ) (rad : Array E) {x y : Panel} (b : ℕ) (j : Fin 256)
    (ok : ∀ r, r < start+2*d*(b+1) → x r j = y r j) :
    unpack d start rad x b j = unpack d start rad y b j := by
  rw [Nat.mul_succ] at ok
  unfold unpack
  dsimp only
  rw [component_agrees _ _ rad (x:=x) (y:=y) j (fun r _ h => ok r (by omega)),
    component_agrees _ _ rad (x:=x) (y:=y) j (fun r _ h => ok r (by omega))]

theorem prefix₁ (a : Profile) (b : Fin a.width) (j : Fin 256) {r : ℕ}
    (hr : r < 96*a.width + 2*8*(b.val+1)) :
    r*256+j.val < (shape .first a).rows := by
  rw [(DigitCheck.first_shape a).2.2.2.1]
  omega

theorem prefix₂ (a : Profile) (b : Fin (Second.blocks a)) (j : Fin 256) {r : ℕ}
    (hr : r < 5*1024*4 + 2*32*(b.val+1)) :
    r*256+j.val < 4*(shape .second a).rows := by
  have count : 4*(shape .second a).rows = 5*1024*1024 + 32*1536*Second.blocks a := by
    cases a <;> decide +kernel
  rw [count]
  omega

theorem decoded₁_exact (a : Profile) (u : Array F) (b : Fin a.width) (j : Fin 256) :
    unpack 8 (96*a.width) (powers (scalar 65536) 8)
      (compactPanel (shape .first a) a u) b.val j = decoded₁ a u b j := by
  apply unpack_agrees
  intro r h
  have fit := (shape .first a).fits.1
  have bound := prefix₁ a b j h
  exact compact_at _ a u r j (DigitCheck.first_shape a).1 (by omega)

theorem decoded₂_exact (a : Profile) (u : Array F) (b : Fin (Second.blocks a)) (j : Fin 256) :
    unpack 32 (5*1024*4) (powers (scalar 16) 32)
      (plainPanel (shape .second a) u) b.val j = decoded₂ a u b j := by
  apply unpack_agrees
  intro r h
  have fit := (shape .second a).fits.2.1
  unfold Shape.active at fit
  have bound := prefix₂ a b j h
  exact plain_at _ u r j (by omega)

theorem planeSum₁ (h : Header) (c : Claims) (s u : Array F)
    (ok : Equations (.source h c s) u) :
    contraction₁ h (compactPanel (shape .first h.x.profile) h.x.profile u) = model h.q.value := by
  rw [← source_eval h c s u ok]
  simp only [compactPanel,map_add,map_sum,map_smul,smul_eq_mul,contract₁,against]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ac_rfl

theorem planeSum₂ (h : Second.Header) (c : Claims) (s u : Array F)
    (ok : Equations (.carried h c s) u) :
    contraction₂ h (plainPanel (shape .second h.a) u) = model h.previous.value := by
  rw [← carried_eval h c s u ok]
  simp only [plainPanel,map_sum,map_smul,smul_eq_mul,contract₂,against]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Cryptix.CertiAkita.Direct.Product.Fold
