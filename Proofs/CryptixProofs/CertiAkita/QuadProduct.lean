import CryptixProofs.CertiAkita.QuadProductCodec
import CryptixProofs.CertiAkita.QuadProductModel

/-!
# Canonical input and model of the complete quadratic fixture

The input and the four output vectors are tied to one stride. The two
checks in the executable always succeed for a correctly framed input.
The raw output is the signed trace over all 8j±1 automorphisms and the
last 32 bytes carry the direct extension dot product.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadProduct

open QuadField (E model)
open QuadTrace (liftSlots)

attribute [local irreducible] compute agrees QuadRing.dot encode decode?

theorem fixture_iff (d : ℕ) (src wire : ByteArray) :
    fixture? d src = some wire ↔
      ∃ n, stride? d = some n ∧ ∃ v : Vector E (4*n),
        (src.size = 4*n*32 ∧ ∀ i : Fin (4*n),
          src.extract (32*i.val) (32*i.val+32) = QuadField.encode (v.get i)) ∧
        encode (compute (leftSlots v) (rightSlots v)) = wire := by
  rw [fixture?,Option.bind_eq_bind,Option.bind_eq_some_iff]
  apply exists_congr
  intro n
  apply and_congr_right
  intro pick
  have live := (stride_spec pick).2.1
  rw [Option.bind_eq_bind,Option.bind_eq_some_iff]
  apply exists_congr
  intro v
  rw [decode_iff,dite_eq_left live]
  simp only [compute_agrees,↓reduceIte,Option.some.injEq]

structure Receipt (d : ℕ) (src wire : ByteArray) (n : ℕ) (v : Vector E (4*n))
    (out : Output n) : Prop where
  selected : stride? d = some n
  dimension : d = 4*n
  positive : 0 < n
  power : ∃ s : ℕ, n = 2^s
  inputSize : src.size = d*32
  coordinates : ∀ i : Fin (4*n),
    src.extract (32*i.val) (32*i.val+32) = QuadField.encode (v.get i)
  outputSize : wire.size = d*64 + 32
  encoded : encode out = wire
  left : lift out.left.get = QuadTrace.flatten (QuadTrace.psi (liftSlots (leftSlots v)))
  right : lift out.right.get = QuadTrace.flatten (QuadTrace.psi (liftSlots (rightSlots v)))
  product : lift out.product.get = QuadTrace.convolution (lift out.left.get)
    (QuadTrace.sigmaNeg (lift out.right.get))
  raw : lift out.raw.get = QuadTrace.rawTrace (lift out.product.get)
  recovered : model out.recovered =
    QuadTrace.dot (liftSlots (leftSlots v)) (liftSlots (rightSlots v))
  real : out.recovered.re = out.product.get ⟨0,by omega⟩
  imag : out.recovered.im =
    (out.product.get ⟨n,by omega⟩ - out.product.get ⟨3*n,by omega⟩) * QuadField.half

theorem fixture_valid {d : ℕ} {src wire : ByteArray} (ok : fixture? d src = some wire) :
    ∃ n, ∃ v : Vector E (4*n), ∃ out, Receipt d src wire n v out := by
  obtain ⟨n,pick,v,⟨size,coordinates⟩,rfl⟩ := (fixture_iff ..).mp ok
  obtain ⟨dim,live,power⟩ := stride_spec pick
  let L := leftSlots v
  let R := rightSlots v
  obtain ⟨re,im⟩ := compute_coordinates live L R
  refine ⟨n,v,compute L R,pick,dim,live,power,?_,coordinates,?_,rfl,compute_left ..,
    compute_right ..,compute_product ..,compute_raw live power ..,?_,re,im⟩
  · rw [dim]
    exact size
  · rw [dim,encode_size]
  · rw [compute_recovered,QuadTrace.model_dot]

end Cryptix.CertiAkita.QuadProduct
