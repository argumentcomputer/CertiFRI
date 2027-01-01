import Cryptix.CertiAkita.DirectTraceLine
import CryptixProofs.CertiAkita.QuadTraceField
import CryptixProofs.CertiAkita.QuadCubeData

/-!
# Two selectors for one committed ring

The input is the actual flat array of base digits. A split after
bits 8 and 9 exposes exactly the four coefficient quarters consumed
by the existing quadratic decoder. No new coefficient commitment or
inverse of a query-dependent scalar is used.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.TraceLine

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F half embed u)
open Reduction (Pending)

open QuadField (K L model)
open QuadCube (basis)
open Polynomial (C X)

def address (i j : ℕ) := 1024*(i/256) + 256*j + i%256

def raw (v : Array F) (i : ℕ) (j : Fin 4) :=
  v.getD (address i j.val) 0

def ringBlock (v : Array F) (b : ℕ) : QuadRing.Packed 256 :=
  fun j k => v.getD (1024*b + 256*j.val+k.val) 0

def slots (v : Array F) (i : ℕ) :=
  QuadRing.decode (ringBlock v (i/256)) (Fin.ofNat 256 i)

theorem quarters (v : Array F) (i : ℕ) :
    slots v i = ((⟨raw v i 0,(raw v i 1 - raw v i 3)*half⟩ : E),
      (⟨raw v i 2,(raw v i 1 + raw v i 3)*half⟩ : E)) := rfl

theorem original_block (v : Array F) (b : ℕ) :
    QuadRing.psi (fun k : Fin 256 => slots v (256*b+k.val)) = ringBlock v b := by
  have eq : (fun k : Fin 256 => slots v (256*b+k.val)) =
      QuadRing.decode (ringBlock v b) := by
    funext k
    have idx : Fin.ofNat 256 (256*b+k.val) = k := Fin.ext (by simp [Fin.ofNat])
    rw [slots,show (256*b+k.val)/256=b by omega,idx]
  rw [eq,QuadTrace.exec_psi_decode]

def pair (a : Selector) (v : E × E) :=
  model a.low * model v.1 + model a.high * model v.2

def quarterWeight (x y : E) (j : Fin 4) :=
  basis [model x,model y] j.val

theorem half_double : 2 * model (embed half) = 1 := by
  have two : model (embed 2) = 2 := by simp [map_ofNat]
  rw [← two,QuadField.model_embed,QuadField.model_embed,← map_mul,← QuadField.scalar_mul,
    QuadField.twice_half]
  simp

theorem u_square : model u * model u = 2 := by
  rw [← QuadField.model_mul,QuadField.u_square]
  simp [map_ofNat]

theorem scalar_pair (a b : F) :
    model ⟨a,b⟩ = model (embed a) + model u * model (embed b) := by
  rw [← QuadField.model_mul,← QuadField.model_add]
  congr 1
  change (⟨a,b⟩ : E) = ⟨a+(0*b+2*1*0),0+(0*0+1*b)⟩
  simp

private theorem distribute (m w a b c d x y z t : L)
    (hm : 2*m=1) (hw : w*w=2) :
    m*(a+w*m*(b-d)) * (x+w*((y-t)*m)) + m*(c+w*m*(b+d)) * (z+w*((y+t)*m)) +
    (m*(a-w*m*(b-d)) * (x-w*((y-t)*m)) + m*(c-w*m*(b+d)) * (z-w*((y+t)*m))) =
      a*x + b*y + c*z + d*t := by
  calc
    _ = (2*m)*(a*x+c*z) + 4*m^3*(w*w)*(b*y+d*t) := by ring
    _ = (2*m)*(a*x+c*z) + (2*m)^3*(b*y+d*t) := by rw [hw];ring
    _ = _ := by rw [hm];ring

theorem selector_eq (x y : E) (v : Array F) (i : ℕ) :
    pair (weights x y).1 (slots v i) + star (pair (weights x y).2 (slots v i)) =
      ∑ j : Fin 4, quarterWeight x y j * model (embed (raw v i j)) := by
  have basis4 (a b : L) (f : Fin 4 → L) :
      (∑ j : Fin 4, basis [a,b] j.val * f j) =
      (1-a)*(1-b)*f 0+a*(1-b)*f 1+(1-a)*b*f 2+a*b*f 3 := by
    simp only [Fin.sum_univ_four,QuadCube.basis_cons,show ∀ i, basis [] i = 1 by intro i;rfl]
    norm_num
  rw [quarters]
  unfold quarterWeight
  rw [basis4]
  have st (a : F) : star (model (embed a)) = model (embed a) := by
    rw [← QuadField.model_conj]
    simp [QuadField.E.conj,embed]
  have su : star (model u) = -model u := by
    rw [← QuadField.model_conj,← QuadField.model_neg]
    congr 1
  have sub (a b : F) : model (embed ((a-b)*half)) =
      (model (embed a) - model (embed b))*model (embed half) := by simp
  have add (a b : F) : model (embed ((a+b)*half)) =
      (model (embed a) + model (embed b))*model (embed half) := by simp
  have sm (a b : L) : star (a*b)=star a*star b := (star_mul _ _).trans (mul_comm ..)
  simp only [pair,weights,QuadField.model_mul,QuadField.model_add,QuadField.model_sub,
    QuadField.model_one,QuadField.model_conj,scalar_pair,sub,add,
    star_add,sm,star_star,star_sub,st,su,star_one,star_neg,neg_neg,neg_mul,← sub_eq_add_neg]
  exact distribute _ _ _ _ _ _ _ _ _ _ half_double u_square

end Cryptix.CertiAkita.Direct.TraceLine
