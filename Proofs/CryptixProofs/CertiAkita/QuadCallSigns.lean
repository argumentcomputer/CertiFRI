import CryptixProofs.CertiAkita.QuadCallRows
import CryptixProofs.CertiAkita.QuadWeight

/-! # Two complete sign banks suffice for the executable public factor -/

noncomputable section
namespace Cryptix.CertiAkita.QuadCalls

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open LinkDigest (Space toDigest)
open LinkPath (Hash)
open LinkCoin.Calls (blocks)
open QuadPath (channel parent drawPlace)
open QuadWire (Header Progress)
open LinkCoin (signPlace signIndex signBuffer)

def address (seed : Digest64) (side : Bool) {n : ℕ} (size : n ≤ 65536)
    (j : Fin (2*n)) : Space :=
  signPlace seed (signIndex side ⟨j.val/2,by omega⟩ ⟨j.val%2,by omega⟩)

theorem bank (H : Hash) (seed : P3.Digest64) (side : Bool) (n : ℕ) (size : n ≤ 65536) :
    Access H (2*n) (2*n) (fun G => ∀ i : Fin n,
      (channel G).signs seed side.toNat i.val = (channel H).signs seed side.toNat i.val) := by
  have cost (j : Fin (2*n)) : blocks (address (toDigest seed) side size j) = 1 :=
    LinkCoin.Calls.sign_blocks ..
  refine (row H _ _ cost).map ?_
  intro G hit i
  change (channel G).signs seed side.toNat (Fin.castLE size i).val =
    (channel H).signs seed side.toNat (Fin.castLE size i).val
  rw [QuadPath.channel_sign G seed side (Fin.castLE size i),
    QuadPath.channel_sign H seed side (Fin.castLE size i)]
  apply congrArg signBuffer
  funext b
  let j : Fin (2*n) := ⟨2*i.val+b.val,by omega⟩
  have e : address (toDigest seed) side size j =
      signPlace (toDigest seed) (signIndex side (Fin.castLE size i) b) := by
    unfold address
    apply congrArg (signPlace _)
    apply congrArg₂ (signIndex _)
    · exact Fin.ext (by simp only [j,Fin.val_castLE]; omega)
    · exact Fin.ext (by simp only [j]; omega)
  simpa only [e] using hit j

theorem weight (H : Hash) (t : Header) (a : LinkAxis.Axes) (sel : t.nv = 30 ∨ t.nv = 32) :
    Access H (4*2^(t.nv/2)) (4*2^(t.nv/2)) (fun G =>
      QuadWeight.kernel (channel G) t a = QuadWeight.kernel (channel H) t a) := by
  have n := LinkCoin.sign_width sel
  have acc := (bank H t.seed false _ n).and (bank H t.seed true _ n)
  rw [← Nat.add_mul] at acc
  refine acc.map ?_
  rintro G ⟨lo,hi⟩
  funext i j
  have l : (channel G).signs t.seed 0 i.val = (channel H).signs t.seed 0 i.val := lo i
  have r : (channel G).signs t.seed 1 j.val = (channel H).signs t.seed 1 j.val := hi j
  simp only [QuadWeight.kernel,QuadWeight.flag,l,r]

attribute [local irreducible] QuadKernel.weight QuadKernel.marginal QuadKernel.eqs
  QuadKernel.table QuadCube.evaluate QuadWeight.kernel

theorem factor {H : Hash} {t : Header} {a : LinkAxis.Axes} {pt : Array QuadField.E}
    {v : QuadField.E} (sel : t.nv = 30 ∨ t.nv = 32)
    (ok : QuadKernel.factor? (channel H) t a pt = some v) :
    Access H (4*2^(t.nv/2)) (4*2^(t.nv/2))
      (fun G => QuadKernel.factor? (channel G) t a pt = some v) := by
  refine (weight H t a sel).map ?_
  intro G same
  obtain ⟨u,guarded,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨z,lengths,_⟩ := Option.bind_eq_some_iff.mp rest
  have other : ∃ w, QuadKernel.factor? (channel G) t a pt = some w :=
    ⟨_,Option.bind_eq_some_iff.mpr ⟨u,guarded,Option.bind_eq_some_iff.mpr ⟨z,lengths,rfl⟩⟩⟩
  obtain ⟨w,hw⟩ := other
  have eq := QuadWeight.weight_exact _ _ _ _ _ hw
  rw [same,← QuadWeight.weight_exact _ _ _ _ _ ok] at eq
  exact hw.trans (congrArg some (QuadField.model_injective eq))

end Cryptix.CertiAkita.QuadCalls
