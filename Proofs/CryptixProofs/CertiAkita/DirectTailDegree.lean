import CryptixProofs.CertiAkita.DirectTailDegreeImages

/-!
# Degree bounds for the executable packed tail projection

Any fixed family of signed lanes is allowed. Varying one product
coordinate gives degree at most one. Varying the batching challenge
gives degree at most 1888 for the linear weights and 1889 for the
public target, with only the energy term at exponent 1889.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F)
open Reduction.Projection (eqTable grid Grid powers rotate rowDot scalar scale suffix sum)

open Product (Degree Geometric Entries Path bank)

variable {t n : ℕ} {a : E → E} {xs : E → List E}

theorem evaluateWith_degree (h : Header) (setup : Array F) (ch : ℕ → QuadShell.Challenge)
    (alpha : Degree t a) (pt : Path n xs) :
    Degree (1888*t+n) (fun x => evaluateWith h setup ch (a x) (xs x)) :=
  ((response_degree h setup alpha.bank pt).add (imageTerms_degree h setup ch alpha.bank pt)).add
    (Product.suffix_degree setup
      (chi:=fun x i => (grid (xs x)).get (262144+36864*blocks h.a+i))
      alpha.bank (fun i => pt.grid_degree (262144+36864*blocks h.a+i)))

theorem evaluate_degree (h : Header) (setup : Array F)
    (alpha : Degree t a) (pt : Path n xs) :
    Degree (1888*t+n) (fun x => evaluate h setup (a x) (xs x)) :=
  evaluateWith_degree h setup (lane (seed h)) alpha pt

theorem evaluate_coord (h : Header) (setup : Array F) (alpha : E) (left right : List E) :
    Degree 1 (fun x => evaluate h setup alpha (left ++ [x] ++ right)) :=
  evaluate_degree h setup (Product.fixed 0 alpha) (Path.line left right)

theorem evaluate_alpha (h : Header) (setup : Array F) (point : List E) :
    Degree 1888 (fun x => evaluate h setup x point) :=
  evaluate_degree h setup Product.variable_degree (Path.constant point)

theorem leading_degree (h : Header) (alpha : Degree t a) :
    Degree (1888*t) (fun x => Product.leading (bank (a x)) h.prev.value h.prev.cm h.opening) :=
  Product.leading_degree alpha.bank h.prev.value h.prev.cm h.opening

theorem targetRows_degree (h : Header) {l : E → Array E} (power : Geometric t l) :
    Degree (1889*t) (fun x => Product.leading (l x) h.prev.value h.prev.cm h.opening +
      (l x)[1889]! * scalar h.energy) :=
  ((Product.leading_degree power h.prev.value h.prev.cm h.opening).mono
    (Nat.mul_le_mul_right t (by decide : 1888 ≤ 1889))).add
      ((power.slot 1889).times (scalar h.energy))

theorem target_degree (h : Header) (alpha : Degree t a) :
    Degree (1889*t) (fun x => target h (a x)) :=
  targetRows_degree h alpha.bank

theorem target_alpha (h : Header) : Degree 1889 (target h) :=
  target_degree h Product.variable_degree

theorem target_split (h : Header) (alpha : E) :
    QuadField.model (target h alpha) =
      QuadField.model (Product.leading (bank alpha) h.prev.value h.prev.cm h.opening) +
        QuadField.model alpha ^ 1889 * QuadField.model (scalar h.energy) := by
  change QuadField.model (Product.leading (bank alpha) h.prev.value h.prev.cm h.opening +
    (bank alpha)[1889]! * scalar h.energy) = _
  rw [QuadField.model_add,QuadField.model_mul,Product.power_at _ (by decide : 1889 < 1894)]

end Cryptix.CertiAkita.Direct.Tail
