import CryptixProofs.CertiAkita.DirectFoldResponseSplit
import CryptixProofs.CertiAkita.DirectFoldImagesBlocks

/-!
# The 1,280 high equations at each of the two direct folds

The matrix identity on the registered array yields both equalities
on a single response tensor. Its image is determined by the signed
lane convolutions, and its contraction by the carried evaluations.
These identities by themselves do not supply a registered array.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open DigitCheck (shape)

def imageRow (j : Fin 1024) : Row := .inr (.inr (.inr (.inl j)))

def carrierRow (j : Fin 256) : Row := .inr (.inr (.inr (.inr j)))

def responseContract₁ (h : Header) (z : ResponseTensor (8*h.x.profile.width)) :=
  let xs := h.q.point
  let rad := powers (Reduction.Projection.scalar 65536) 8
  let pos := eqTable ((xs.drop 10).take h.x.profile.width.log2)
  responseContract (fun i => pos[i/8]! * rad[i%8]!) (eqTable (xs.take 2)) z

def responseContract₂ (h : Second.Header) (z : ResponseTensor 1024) :=
  let p := h.previous.point
  let pos := eqTable ((p.drop 10).take 10)
  responseContract (fun i => pos[i]!) (eqTable (p.take 2)) z

theorem response_image₁_iff (h : Header) (c : Claims) (s u : Array F) (j : Fin 1024) :
    let t := Instance.source h c s
    let r := imageRow j
    against t.layout u (weight (selectRow r) t) + bias (selectRow r) t = expected t r ↔
    responseImage s (totalZ₁ (shape .first h.x.profile) h u) j =
      imageTotal₁ (shape .first h.x.profile) h u (fun g => imageRows₁ h g j) := by
  have slot : (order (imageRow j)).val = 609+j.val := image_order j
  exact response_split₁ h c s u (imageRow j) (by omega)
    (fun g => imageRows₁ h g j) (fun g => by rw [selectRow,slot,foldImages₁_image])

theorem response_carrier₁_iff (h : Header) (c : Claims) (s u : Array F) (j : Fin 256) :
    let t := Instance.source h c s
    let r := carrierRow j
    against t.layout u (weight (selectRow r) t) + bias (selectRow r) t = expected t r ↔
    responseContract₁ h (totalZ₁ (shape .first h.x.profile) h u) j =
      imageTotal₁ (shape .first h.x.profile) h u (fun g => carrierRows₁ h g j) := by
  have slot : (order (carrierRow j)).val = 1633+j.val := contraction_order j
  exact response_split₁ h c s u (carrierRow j) (by omega)
    (fun g => carrierRows₁ h g j) (fun g => by rw [selectRow,slot,foldImages₁_carrier])

theorem response_equations₁ (h : Header) (c : Claims) (s u : Array F)
    (ok : (Instance.source h c s).MatrixHolds u) :
    (∀ j, responseImage s (totalZ₁ (shape .first h.x.profile) h u) j =
      imageTotal₁ (shape .first h.x.profile) h u (fun g => imageRows₁ h g j)) ∧
    (∀ j, responseContract₁ h (totalZ₁ (shape .first h.x.profile) h u) j =
      imageTotal₁ (shape .first h.x.profile) h u (fun g => carrierRows₁ h g j)) := by
  have rows := (unbatch _ _).mp ok
  exact ⟨fun j => (response_image₁_iff h c s u j).mp (rows _),
    fun j => (response_carrier₁_iff h c s u j).mp (rows _)⟩

private theorem im (m : ℕ) (s : Array F) (j : Fin 1024) (z : ResponseTensor m) :
    imageMap s m j z = responseImage s z j := rfl

private theorem con (m : ℕ) (f : ℕ → E) (src : Array E) (j : Fin 256) (z : ResponseTensor m) :
    contractMap m f src j z = responseContract f src z j := rfl

theorem image₂_at (h : Second.Header) (s : Array F) (j : Fin 1024) (z : ResponseTensor 1024) :
    responseMap₂ h s (imageRow j) z = responseImage s z j := by
  dsimp only [responseMap₂,responseMap,imageRow,Sum.elim_inr,Sum.elim_inl]
  rw [im]

theorem contract₂_at (h : Second.Header) (s : Array F) (j : Fin 256) (z : ResponseTensor 1024) :
    responseMap₂ h s (carrierRow j) z = responseContract₂ h z j := by
  dsimp only [responseMap₂,responseMap,carrierRow,Sum.elim_inr,responseContract₂]
  rw [con]

theorem response_image₂_iff (h : Second.Header) (c : Claims) (s u : Array F) (j : Fin 1024) :
    let t := Instance.carried h c s
    let r := imageRow j
    against t.layout u (weight (selectRow r) t) + bias (selectRow r) t = expected t r ↔
    responseImage s (totalZ₂ (shape .second h.a) u) j =
      imageTotal₂ (shape .second h.a) u (fun g => imageRows₂ h g j) := by
  have slot : (order (imageRow j)).val = 609+j.val := image_order j
  have eq := response_split₂ h c s u (imageRow j) (by omega)
    (fun g => imageRows₂ h g j) (fun g => by rw [selectRow,slot,foldImages₂_image])
  dsimp only [Instance.layout] at eq
  rw [image₂_at] at eq
  exact eq

theorem response_carrier₂_iff (h : Second.Header) (c : Claims) (s u : Array F) (j : Fin 256) :
    let t := Instance.carried h c s
    let r := carrierRow j
    against t.layout u (weight (selectRow r) t) + bias (selectRow r) t = expected t r ↔
    responseContract₂ h (totalZ₂ (shape .second h.a) u) j =
      imageTotal₂ (shape .second h.a) u (fun g => carrierRows₂ h g j) := by
  have slot : (order (carrierRow j)).val = 1633+j.val := contraction_order j
  have eq := response_split₂ h c s u (carrierRow j) (by omega)
    (fun g => carrierRows₂ h g j) (fun g => by rw [selectRow,slot,foldImages₂_carrier])
  dsimp only [Instance.layout] at eq
  rw [contract₂_at] at eq
  exact eq

theorem response_equations₂ (h : Second.Header) (c : Claims) (s u : Array F)
    (ok : (Instance.carried h c s).MatrixHolds u) :
    (∀ j, responseImage s (totalZ₂ (shape .second h.a) u) j =
      imageTotal₂ (shape .second h.a) u (fun g => imageRows₂ h g j)) ∧
    (∀ j, responseContract₂ h (totalZ₂ (shape .second h.a) u) j =
      imageTotal₂ (shape .second h.a) u (fun g => carrierRows₂ h g j)) := by
  have rows := (unbatch _ _).mp ok
  exact ⟨fun j => (response_image₂_iff h c s u j).mp (rows _),
    fun j => (response_carrier₂_iff h c s u j).mp (rows _)⟩

end Cryptix.CertiAkita.Direct.Product.Fold
