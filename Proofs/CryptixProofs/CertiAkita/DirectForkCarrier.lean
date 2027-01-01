import CryptixProofs.CertiAkita.DirectForkImage
import CryptixProofs.CertiAkita.QuadShellCancel

/-!
# Partial values of a recovered block

The carrier map is linear over base columns and permits arbitrary
quadratic weights at each residue class. Two consistent contractions
at distinct signed challenges determine this block's partial vector.
Other parts of the two responses are unrestricted.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)

open QuadPartial (carrier_mul weighted_convolution convolution_sum)
variable {m n : ℕ}

abbrev Weights (m : ℕ) := Fin m → Fin 4 → L

def mix (w : Weights m) (v : Fin m → Fin 1024 → K) (j : Fin 256) :=
  ∑ i, ∑ r, w i r * algebraMap K L (v i (coefficient j r))

def project (w : Weights m) (x : Columns 1024 m) := mix w (values x)

def scalarLane (c : Challenge) := liftCarrier (lift c.get)

def Partials (w : Weights m) (x : Sample n m) (e : Fin n → Fin 256 → L) :=
  ∀ j, project w x.output j = ∑ b, convolution (scalarLane (x.lanes b)) (e b) j

theorem mix_sub (w : Weights m) (x y : Fin m → Fin 1024 → K) :
    mix w (x-y) = mix w x - mix w y := by
  funext j
  simp only [mix,Pi.sub_apply,map_sub,mul_sub,Finset.sum_sub_distrib]

theorem mix_lane (w : Weights m) (c : Challenge) (z : Fin m → Fin 1024 → K) :
    mix w (acted (raised c) z) = convolution (scalarLane c) (mix w z) := by
  funext j
  let term := fun (i : Fin m) (r : Fin 4) (k : Fin 256) =>
    w i r * algebraMap K L (z i (coefficient k r))
  have outer := convolution_sum (scalarLane c) (fun i k => ∑ r, term i r k) j
  refine Eq.trans ?_ outer.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [convolution_sum (scalarLane c) (term i)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [acted,raised,carrier_mul]
  exact weighted_convolution (lift c.get) (fun k => z i (coefficient k r)) (w i r) j

theorem mix_step (w : Weights m) (c d : Challenge) (z : Fin m → Fin 1024 → K) :
    mix w (acted (step c d) z) = convolution (scalarLane c) (mix w z) -
      convolution (scalarLane d) (mix w z) := by
  have split : acted (step c d) z = acted (raised c) z - acted (raised d) z := by
    funext i
    rw [acted,step_eq,minus_left]
    rfl
  rw [split,mix_sub,mix_lane,mix_lane]

theorem carrier_injective {c d : Challenge} (hc : QuadShell.Valid c) (hd : QuadShell.Valid d)
    (ne : c ≠ d) {x y : Fin 256 → L}
    (eq : convolution (scalarLane c) x - convolution (scalarLane d) x =
      convolution (scalarLane c) y - convolution (scalarLane d) y) : x = y := by
  apply sub_eq_zero.mp
  apply QuadShell.cancel hc hd ne
  rw [minus_right,minus_right]
  have rearrange (a b c d : Fin 256 → L) (ok : a-b = c-d) : a-c = b-d := by
    rw [sub_eq_iff_eq_add,← sub_add_cancel a b,ok]
    abel
  exact rearrange _ _ _ _ eq

theorem partial_exact {x y : Sample n m} {z : Columns 1024 m} {i : Fin n}
    {w : Weights m} {e : Fin n → Fin 256 → L}
    (hc : QuadShell.Valid (x.lanes i)) (hd : QuadShell.Valid (y.lanes i))
    (ok : recover? i x y = some z) (left : Partials w x e) (right : Partials w y e) :
    project w z = e i := by
  obtain ⟨near,_,eq⟩ := characterized.mp ok
  apply carrier_injective hc hd near.1
  rw [project,← mix_step,acted_eq eq,mix_sub]
  funext j
  change project w x.output j - project w y.output j = _
  rw [left,right]
  exact isolate near (fun b c => convolution (scalarLane c) (e b) j)

end Cryptix.CertiAkita.Direct.Fork
