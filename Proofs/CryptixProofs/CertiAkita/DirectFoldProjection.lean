import CryptixProofs.CertiAkita.DirectFoldCoefficients
import CryptixProofs.CertiAkita.DirectFoldResponse
import CryptixProofs.CertiAkita.DirectFoldImages
import CryptixProofs.CertiAkita.DirectFoldBinary

/-!
# Unbatched equations for the two concrete verifier projections

The first response uses the four adjacent nibble weights and a
translation on the all-ones grid. The carried response reads the
same four coordinates individually and has no translation. The two
binary paths always start after the compact main rows.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims)
open Reduction.Projection (main ones scalar)

def compact (w : ℕ → L) (h : Header) (s : Array F) (g : Grid) (low high : Array E) :=
  response₁ w h s low high + foldImages₁ w h g - outerImages₁ w h s g

def nibble (xs : List E) :=
  sum 4 fun j => (eqTable (xs.take 2))[j]! * scalar (16^j)

def sourceWeight (w : ℕ → L) (h : Header) (s : Array F) (xs : List E) :=
  let rest := xs.drop 2
  model (nibble xs) *
    compact w h s (grid rest) (eqTable (rest.take 10)) (eqTable (rest.drop 10))

def carriedWeight (w : ℕ → L) (h : Second.Header) (s : Array F) (xs : List E) :=
  response₂ w h s xs + (foldImages₂ w h (grid xs) - outerImages₂ w h s (grid xs))

def translation (w : ℕ → L) (h : Header) (s : Array F) :=
  let a := h.x.profile
  model (scalar 2184) * compact w h s (ones a)
    (Array.replicate 1024 1) (Array.replicate (24*a.width) 1)

theorem Pick.compact (w : ℕ → L) (h : Header) (c : Claims) (s : Array F)
    (g : Grid) (low high : Array E) :
    Pick w 0 (fun a => main (first h c s a) g low high) (Fold.compact w h s g low high) :=
  ((Pick.response_first h c s low high).add (pick_pathFold w h c s g)).sub
    (pick_pathMain w h c s g)

theorem Pick.source (w : ℕ → L) (h : Header) (c : Claims) (s : Array F) (xs : List E) :
    Pick w 0 (fun a => matrix₁ (first h c s a) xs)
      (sourceWeight w h s xs + Fold.binary w s (bit xs (36864*h.x.profile.width))) := by
  let rest := xs.drop 2
  exact (Pick.byConst (nibble xs) (Pick.compact w h c s (grid rest)
    (eqTable (rest.take 10)) (eqTable (rest.drop 10)))).add
    (Pick.binary w s (bit xs (36864*h.x.profile.width)))

theorem Pick.carried (w : ℕ → L) (h : Second.Header) (c : Claims) (s : Array F) (xs : List E) :
    Pick w 0 (fun a => matrix₂ (second h c s a) xs)
      (carriedWeight w h s xs + Fold.binary w s (bit xs (Second.mainCount h.a/4))) :=
  ((Pick.response_second h c s xs).add (pick_imageTerms w h c s xs)).add
    (Pick.binary w s (bit xs (Second.mainCount h.a/4)))

theorem Pick.target₁ (w : ℕ → L) (h : Header) (c : Claims) (s : Array F) :
    Pick w 0 (fun a => Product.target₁ (first h c s a))
      (publicValue w h.q.value h.cm h.opening - translation w h s) := by
  let a := h.x.profile
  exact (Pick.leading w h.q.value h.cm h.opening).sub (Pick.byConst (scalar 2184)
    (Pick.compact w h c s (ones a) (Array.replicate 1024 1)
      (Array.replicate (24*a.width) 1)))

theorem Pick.target₂ (w : ℕ → L) (h : Second.Header) (c : Claims) (s : Array F) :
    Pick w 0 (fun a => Product.target₂ (second h c s a))
      (publicValue w h.previous.value h.previous.cm h.opening) :=
  Pick.leading w h.previous.value h.previous.cm h.opening

end Cryptix.CertiAkita.Direct.Product.Fold
