import CryptixProofs.CertiAkita.DirectForkFamily
import CryptixProofs.CertiAkita.DirectSignedResponseAction

/-!
# Image of an extracted block

Equal image records on an adjacent pair force the public setup
action on the recovered block to equal the corresponding record.
The responses themselves need not be honest folds of a common table.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)

open Product.Fold (signedAction)
open QuadPartial (convolution_assoc sum_right)

variable {n m : ℕ}

def values (z : Columns 1024 m) := fun j => lift (z j)
def image (s : Array F) (z : Columns 1024 m) := signedAction s (values z)

def Images (s : Array F) (x : Sample n m) (t : Fin n → Fin 1024 → K) :=
  ∀ k, image s x.output k = ∑ b, convolution (raised (x.lanes b)) (t b) k

def acted (c : Fin 1024 → K) (z : Fin m → Fin 1024 → K) := fun j => convolution c (z j)

theorem image_scaled (s : Array F) (c : Fin 1024 → K) (z : Fin m → Fin 1024 → K) :
    signedAction s (acted c z) = convolution c (signedAction s z) := by
  funext k
  simp only [signedAction,acted,convolution_assoc]
  exact (sum_right c (fun i => convolution (z i)
    (lift (QuadCompress.matrix s 1024 m 0 i))) k).symm

theorem image_sub (s : Array F) (x y : Fin m → Fin 1024 → K) :
    signedAction s (x-y) = signedAction s x - signedAction s y := by
  funext k
  simp only [signedAction,Pi.sub_apply,minus_left,Finset.sum_sub_distrib]

variable {x y : Sample n m} {z : Columns 1024 m} {i : Fin n}

theorem acted_eq (eq : Equation i x y z) :
    acted (step (x.lanes i) (y.lanes i)) (values z) = values x.output - values y.output :=
  funext eq

theorem image_step (s : Array F) (eq : Equation i x y z) :
    convolution (step (x.lanes i) (y.lanes i)) (image s z) =
      image s x.output - image s y.output := by
  rw [image,← image_scaled,acted_eq eq,image_sub]
  rfl

theorem image_exact {s : Array F} {t : Fin n → Fin 1024 → K}
    (ok : recover? i x y = some z) (left : Images s x t) (right : Images s y t) :
    image s z = t i := by
  obtain ⟨near,has,eq⟩ := characterized.mp ok
  obtain ⟨_,unit⟩ := Option.isSome_iff_exists.mp has
  apply cancel_step_injective unit
  rw [image_step s eq,step_eq,minus_left]
  funext k
  rw [Pi.sub_apply,Pi.sub_apply,left,right]
  exact isolate near (fun b c => convolution (raised c) (t b) k)

end Cryptix.CertiAkita.Direct.Fork
