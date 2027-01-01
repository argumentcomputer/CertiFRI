import CryptixProofs.CertiAkita.DirectSignedTape
import CryptixProofs.CertiAkita.DirectProductRotate

/-!
# Degree bounds for the response terms in both direct folds

The batching challenge and a single coordinate can be varied
independently. The first 1,889 powers suffice for all the image and
contraction terms. The last five are reserved for the pending values.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open Reduction.Projection (rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

variable {t q r n : ℕ} {a : E → E}
open Reduction (Header)

structure Geometric (t : ℕ) (l : E → Array E) : Prop where
  slot : ∀ i : ℕ, Degree (i*t) (fun x => (l x)[i]!)
  rot : ∀ {d n : ℕ} {v : E → ℕ → E}, d < 1894 →
    (∀ i, i < d → Degree n (fun x => v x i)) →
    Entries ((d-1)*t+n) (fun x => rotate (l x) d (v x))
  length : ∀ {d : ℕ}, d < 1894 → ∀ v x, (rotate (l x) d v).size = d

theorem Degree.bank (h : Degree t a) : Geometric t (fun x => Product.bank (a x)) where
  slot i := h.power 1894 i
  rot := rotated_degree h
  length := fun small v x => rotate_size (a x) small v

variable {l : E → Array E}

theorem Geometric.limit (h : Geometric t l) {i j : ℕ} (lt : i ≤ j) :
    Degree (j*t) (fun x => (l x)[i]!) :=
  (h.slot i).mono (Nat.mul_le_mul_right t lt)

def responseTerms (setup : Array F) (d m limbs : ℕ) (factor : ℕ → E)
    (source radix low high l : Array E) :=
  let v := rotate l d fun k => low[k]!
  let contract := sum d fun k => low[k]! * source[k%4]! * l[1633+k/4]!
  sum m fun i =>
    let image := l[609]! * rowDot setup (d*i) v
    let weight := sum limbs fun j => radix[j]! * high[limbs*i+j]!
    (image + factor i*contract)*weight

private theorem contracted {m b e : ℕ} {l : E → Array E}
    (source : Array E) {low : E → Array E}
    (coeff : ∀ k, k < m → Degree e (fun t => (l t)[b+k/4]!))
    (lo : Entries q low) :
    Degree (e+q) (fun t => sum m fun k => (low t)[k]! * source[k%4]! * (l t)[b+k/4]!) := by
  apply Degree.sum
  intro k hk
  exact (((lo k).times (source[k%4]!)).mul (coeff k hk)).mono (Nat.add_comm ..).le

private theorem shift_bound (t q : ℕ) : 609*t+(1023*t+q) ≤ 1888*t+q := by
  rw [← Nat.add_assoc,← Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right t (by decide)) le_rfl

theorem weighted_digits (radix : Array E) {high : E → Array E}
    (hi : Entries r high) (start d : ℕ) :
    Degree r (fun x => sum d fun j => radix[j]! * (high x)[start+j]!) := by
  apply Degree.sum
  intro i _
  exact Degree.byConst (radix[i]!) (hi (start+i))

theorem response_degree (setup : Array F) {d : ℕ} (dim : d ≤ 1024) (m limbs : ℕ) (factor : ℕ → E)
    (source radix : Array E) {low high : E → Array E}
    (alpha : Geometric t l) (lo : Entries q low) (hi : Entries r high) :
    Degree (1888*t+(q+r)) (fun x => responseTerms setup d m limbs factor source radix
      (low x) (high x) (l x)) := by
  let v := fun x => rotate (l x) d (fun k => (low x)[k]!)
  have rotated : Entries ((d-1)*t+q) v :=
    alpha.rot (v:=fun x i => (low x)[i]!) (by omega : d < 1894) (fun i _ => lo i)
  have sz (x : E) : (v x).size = d := alpha.length (by omega : d < 1894) _ x
  have cd := contracted (m:=d) (b:=1633) (e:=1888*t) (l:=l) source
    (fun k hk => alpha.limit (i:=1633+k/4) (j:=1888) (by omega)) lo
  unfold responseTerms
  dsimp only
  apply Degree.sum
  intro i _
  have img := ((alpha.slot 609).mul (row_degree rotated sz setup (d*i))).mono ((Nat.add_le_add (le_refl (609*t)) (Nat.add_le_add
      (Nat.mul_le_mul_right t (show d-1 ≤ 1023 by omega)) (le_refl q))).trans (shift_bound t q))
  exact ((img.add (Degree.byConst (factor i) cd)).mul
    (weighted_digits radix hi (limbs*i) limbs)).mono (Nat.add_assoc (1888*t) q r).le

variable {κ : Type} [ShellTape κ]

def first (h : Header) (claims : Claims) (s : Array F) (x : E) : Reduction.Projection.Public :=
  ⟨h,claims,s,bank x,powers (Reduction.Projection.scalar 65536) 8,
    (Array.range h.x.profile.width).map (readLane .first (seed h.x h.q h.opening))⟩

def second (h : Second.Header) (claims : Claims) (s : Array F) (x : E) :=
  Second.publicData h claims s x

theorem response_first (h : Header) (c : Claims) (s : Array F)
    {low high : E → Array E} (alpha : Degree t a) (lo : Entries q low) (hi : Entries r high) :
    Degree (1888*t+(q+r)) (fun x =>
      Reduction.Projection.response (first h c s (a x)) (low x) (high x)) := by
  let xs := h.q.point
  let rad := powers (Reduction.Projection.scalar 65536) 8
  let pos := eqTable ((xs.drop 10).take h.x.profile.width.log2)
  exact response_degree s (le_refl 1024) (8*h.x.profile.width) 3 (fun i => pos[i/8]! * rad[i%8]!)
    (eqTable (xs.take 2)) rad alpha.bank lo hi

theorem response_second (h : Second.Header) (c : Claims) (s : Array F)
    {xs : E → List E} (alpha : Degree t a) (pt : Path n xs) :
    Degree (1888*t+n) (fun x => Second.response (second h c s (a x)) (xs x)) := by
  obtain ⟨q,r,eq,lo,hi⟩ := pt.cut 10
  let p := h.previous.point
  let pos := eqTable ((p.drop 10).take 10)
  rw [← eq]
  exact response_degree s (le_refl 1024) 1024 5 (fun i => pos[i]!) (eqTable (p.take 2))
    (powers (Reduction.Projection.scalar 16) 32) alpha.bank lo.entries hi.entries

end Cryptix.CertiAkita.Direct.Product
