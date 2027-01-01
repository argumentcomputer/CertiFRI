import CryptixProofs.CertiAkita.QuadProductRing
import CryptixProofs.CertiAkita.QuadTraceRaw

/-!
# All four rings of the direct quadratic fixture

The product and its extracted coordinates are computed independently
of the scalar dot product. The last output ring, computed from that
dot product, is the full raw 8j±1 trace of the product.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadProduct

open QuadField (F E K scalar model)
open QuadTrace (blockIndex liftPacked liftSlots)

variable {n : ℕ}

theorem flatten_at (P : QuadRing.Packed n) (a : Fin 4) (i : Fin n) :
    (flatten P).get (blockIndex a i) = P a i := by
  have pos : 0 < n := Nat.zero_lt_of_lt i.isLt
  have div : (blockIndex a i).val / n = a.val := by
    rw [QuadTrace.blockIndex_val,Nat.add_comm,Nat.mul_comm a.val,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  have rem : (blockIndex a i).val % n = i.val := by
    rw [QuadTrace.blockIndex_val,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt i.isLt]
  rw [flatten,get_vector]
  simp only [div,rem]

theorem model_flatten (P : QuadRing.Packed n) :
    lift (flatten P).get = QuadTrace.flatten (liftPacked P) := by
  funext j
  obtain ⟨⟨a,i⟩,rfl⟩ := (finProdFinEquiv (m := 4) (n := n)).surjective j
  change scalar ((flatten P).get (blockIndex a i)) =
    QuadTrace.flatten (liftPacked P) (blockIndex a i)
  rw [flatten_at,QuadTrace.flatten_index]
  rfl

theorem model_project (hn : 0 < n) (C : Vector F (4*n)) :
    model (project hn C) = QuadTrace.project hn (lift C.get) := by
  have zero : QuadTrace.offset hn 0 = ⟨0,by omega⟩ := Fin.ext (Nat.zero_mul n)
  have one : QuadTrace.offset hn 1 = ⟨n,by omega⟩ := Fin.ext (Nat.one_mul n)
  have three : QuadTrace.offset hn 3 = ⟨3*n,by omega⟩ := rfl
  rw [QuadTrace.project,zero,one,three]
  apply QuadraticAlgebra.ext
  · rfl
  · change scalar ((C.get ⟨n,by omega⟩ - C.get ⟨3*n,by omega⟩)*QuadField.half) =
      (scalar (C.get ⟨n,by omega⟩) - scalar (C.get ⟨3*n,by omega⟩)) / 2
    rw [QuadField.scalar_mul,QuadField.scalar_sub,QuadField.scalar_half,div_eq_mul_inv]

theorem model_scaled (n : ℕ) (z : E) :
    lift (scaled n z).get = fun k => ((2*n : ℕ) : K) * QuadTrace.embed (model z) k := by
  have choose (P : Prop) [Decidable P] (x : F) :
      scalar (if P then x else 0) = if P then scalar x else 0 := by split <;> rfl
  funext k
  rw [lift,scaled,get_vector,QuadField.scalar_mul,QuadField.scalar_nat,QuadField.scalar_sub,
    QuadField.scalar_add,choose,choose,choose,QuadTrace.embed]
  rfl

theorem compute_left (V W : QuadRing.Slots n) :
    lift (compute V W).left.get = QuadTrace.flatten (QuadTrace.psi (liftSlots V)) := by
  rw [← QuadTrace.model_psi]
  exact model_flatten _

theorem compute_right (V W : QuadRing.Slots n) :
    lift (compute V W).right.get = QuadTrace.flatten (QuadTrace.psi (liftSlots W)) := by
  rw [← QuadTrace.model_psi]
  exact model_flatten _

theorem compute_product (V W : QuadRing.Slots n) :
    lift (compute V W).product.get = QuadTrace.convolution (lift (compute V W).left.get)
      (QuadTrace.sigmaNeg (lift (compute V W).right.get)) :=
  model_product _ _

theorem compute_recovered (V W : QuadRing.Slots n) :
    (compute V W).recovered = QuadRing.dot V W :=
  QuadTrace.exec_recover_psi V W

theorem compute_project (hn : 0 < n) (V W : QuadRing.Slots n) :
    project hn (compute V W).product = (compute V W).recovered := by
  apply QuadField.model_injective
  rw [model_project,compute_product,compute_left,compute_right,
    QuadTrace.project_psi hn QuadField.two_ne,compute_recovered,QuadTrace.model_dot]

theorem compute_raw (hn : 0 < n) (power : ∃ s : ℕ, n = 2^s) (V W : QuadRing.Slots n) :
    lift (compute V W).raw.get = QuadTrace.rawTrace (lift (compute V W).product.get) := by
  rw [QuadTrace.raw_eq_scale hn power QuadField.two_ne]
  funext k
  rw [QuadTrace.scaleTrace,← model_project,compute_project,compute_recovered]
  exact congrFun (model_scaled n (QuadRing.dot V W)) k

theorem compute_coordinates (hn : 0 < n) (V W : QuadRing.Slots n) :
    let out := compute V W
    out.recovered.re = out.product.get ⟨0,by omega⟩ ∧
      out.recovered.im =
        (out.product.get ⟨n,by omega⟩ - out.product.get ⟨3*n,by omega⟩)*QuadField.half := by
  dsimp only
  rw [← compute_project hn]
  exact ⟨rfl,rfl⟩

theorem compute_agrees (hn : 0 < n) (V W : QuadRing.Slots n) :
    agrees hn V W (compute V W) = true := by
  rw [agrees,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  exact ⟨compute_recovered ..,compute_project hn ..⟩

end Cryptix.CertiAkita.QuadProduct
