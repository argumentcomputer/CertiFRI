import CryptixProofs.CertiAkita.LinkGame
import CryptixProofs.CertiAkita.LinkPathWalk

/-!
# Path reconstruction from proof bytes before any oracle lookups

For each packet the raw seed input, signed reports and all coefficient
pairs are selected from the same bytes independently of the challenge
oracle. The fallback input is unreachable on successful parsing.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiFRI.P3 (Digest64)
open LinkDigest (Full toDigest)
open LinkWire (Transcript)
open LinkGame (coeffs)
open Fp128 (F)

def fallback : Input :=
  ⟨⟨⟨Array.replicate 280 0⟩,Cryptix.CertiBlake2b.Digest64.zero,.empty,0,
    Array.size_replicate,by decide⟩,⟨Array.replicate 17904 0⟩,Array.size_replicate,fun _ => (0,0)⟩

/-- The verifier can reject before consuming any coefficient. A total
selector lets the probability bound cover outputs of arbitrary shape. -/
def select (ctx : ByteArray) (root : Digest64) (air wire : ByteArray) : Input :=
  let nonce := (LinkWire.unsigned? wire 0 4).getD 16
  let bs := wire.extract 4 LinkWire.roundsStart
  if h : ctx.size = 280 ∧ air.size ≤ 2^20 ∧ nonce < 16 ∧ bs.size = 17904 then
    ⟨⟨ctx,toDigest root,air,⟨nonce,h.2.2.1⟩,h.1,h.2.1⟩,bs,h.2.2.2,coeffs wire⟩
  else fallback

variable {coins : LinkGame.Fields} {H : Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Digest64}
    {t : Transcript} (h : LinkGame.Receipt H nv ctx root air wire t coins)

def chosen (h : LinkGame.Receipt H nv ctx root air wire t coins) : Input :=
  ⟨⟨ctx,toDigest root,air,⟨t.nonce,h.work⟩,h.ctxSize,h.airBound⟩,
    wire.extract 4 LinkWire.roundsStart,h.bindSize,coeffs wire⟩

attribute [local irreducible] LinkWire.unsigned? fallback LinkDigest.read

theorem select_eq : select ctx root air wire = chosen h := by
  simp only [select,h.nonce,Option.getD_some]
  rw [dite_eq_left (show ctx.size = 280 ∧ air.size ≤ 2^20 ∧ t.nonce < 16 ∧
    (wire.extract 4 LinkWire.roundsStart).size = 17904 from ⟨h.ctxSize,h.airBound,h.work,h.bindSize⟩)]
  rfl

theorem chosen_seed : seedHash (chosen h) H = toDigest t.seed := h.seed.symm

theorem chosen_state (i : ℕ) :
    state (chosen h) H i = LinkGame.stateAt H wire (toDigest t.state0) i := by
  induction i with
  | zero =>
    rw [state,chosen_seed]
    exact h.initial.symm
  | succ i ih => rw [state,ih]; rfl

theorem aligned : Aligned (chosen h) H 0 t.bodies.toList t.point.toList := by
  intro k b r body point
  rw [Array.getElem?_toList] at body point
  have length : k < nv :=
    (Array.getElem?_eq_some_iff.mp point).choose.trans_eq h.rounds.point
  let i : Fin nv := ⟨k,length⟩
  rw [Nat.zero_add,chosen_state]
  exact ⟨Option.some.inj (body.symm.trans (h.coeffs_at i)),(h.read_at i).trans point⟩

end Cryptix.CertiAkita.LinkPath
