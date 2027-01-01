import CryptixProofs.CertiAkita.DirectTailSignPrior
import CryptixProofs.CertiAkita.DirectTailSignProblem
import CryptixProofs.CertiAkita.DirectTailPathBinding
import CryptixProofs.CertiAkita.DirectTailZFold

/-!
# Backward step from the third signed fold

A wrong predecessor with a certified third column must give one of
three outcomes. There is a disagreement on the predecessor path,
a disagreement on the signed response, or a false carrier pair
which agrees under the actual lane draws. The stored column uses
only its integer energy bound throughout this argument.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Cryptix.CertiBlake2b (Digest64)
open QuadField (E F K L model)
open LinkDigest (Space blake)
open TraceLine (Hash Claim)
open SignedMask (Problem)
open DigitCheck (shape)
open Qrom (Prover probability xor)
open ExtractRegistry (World Basis Samples Trial born mass marginal born_nonneg)
open Replay (Route Before Done Explained)
open Rows (pathF pathH decodedE decodedT)
open scoped Classical

open Rows (FConflict ZConflict HConflict)

structure Witness (a : Profile) (s v u : Array F) (H : Hash) (h : Header) : Prop where
  profile : h.a = a
  canonical : header? a h.prev h.bytes = some h
  prior : Prior a s v h.prev
  wrong : ¬TraceLine.Correct v h.prev
  small : ∀ i, Sum.magnitude u i ≤ h.energy.sqrt
  eqs : Rows.System h s (tape H h) u

def Local (s v u : Array F) (H : Hash) (h : Header) :=
  FConflict h.a s v u h.energy.sqrt ∨ ZConflict h s v u (tape H h) h.energy.sqrt

namespace Witness

variable {a : Profile} {s v u : Array F} {H : Hash} {h : Header}

theorem len (e : Witness a s v u H h) : h.prev.point.length = pointSize h.a := by
  rw [e.profile]
  exact (header_exact e.canonical).2.2.2.2.2.1

theorem cap (e : Witness a s v u H h) : h.energy.sqrt ≤ (maxEnergy a).sqrt :=
  Nat.sqrt_le_sqrt (header_exact e.canonical).2.2.2.1

theorem size (e : Witness a s v u H h) : v.size = Second.active h.a := by
  rw [e.profile]
  exact e.prior.1.trans (DigitCheck.second_shape a).2.2.2.1

theorem held (e : Witness a s v u H h) : liveCommit h.a s v = h.prev.cm := by
  rw [← commit_eq h.a s v e.size,e.profile]
  exact e.prior.2.2

theorem disagree (e : Witness a s v u H h) :
    (problem h v u).saved ≠ (problem h v u).actual :=
  fun same => e.wrong (same_correct e.size e.len e.eqs.direct same)

def MatchesFold (h : Header) (v u : Array F) (ch : ℕ → QuadShell.Challenge) :=
  ∀ j : Fin 256,
    (∑ b : Fin (blocks h.a), QuadTrace.convolution (QuadPartial.liftCarrier (laneValues h.a ch b))
      (decodedE u b.val) j) =
    ∑ b : Fin (blocks h.a), QuadTrace.convolution (QuadPartial.liftCarrier (laneValues h.a ch b))
      (partials v h.prev b.val) j

private def action {n : ℕ} (ch : Fin n → QuadShell.Challenge)
    (x : Fin n → Fin 256 → L) (j : Fin 256) :=
  ∑ b, QuadTrace.convolution (QuadPartial.liftCarrier (QuadProduct.lift (ch b).get)) (x b) j

private theorem action_folded (p : Problem) (d : Digest64) (G : Hash)
    (ch : Fin p.n → QuadShell.Challenge)
    (same : ∀ i, ch i = draw G d (i.castLE p.bound))
    (ok : ∀ j, action ch p.saved j = action ch p.actual j) : Folded p d G := by
  rw [funext same] at ok
  exact ok

private theorem as_action (h : Header) (v u : Array F) (ch : ℕ → QuadShell.Challenge)
    (ok : MatchesFold h v u ch) :
    ∀ j, action (n:=(problem h v u).n) (fun b => ch b.val) (problem h v u).saved j =
      action (fun b => ch b.val) (problem h v u).actual j := ok

private theorem reindex (p : Problem) (G : Hash) (d : Digest64)
    (ch : ℕ → QuadShell.Challenge)
    (same : ∀ i : Fin 1024, ch i.val = draw G d i)
    (ok : ∀ j, action (n:=p.n) (fun b => ch b.val) p.saved j =
      action (fun b => ch b.val) p.actual j) : Folded p d G :=
  action_folded p d G (fun b => ch b.val) (fun i => same (i.castLE p.bound)) ok

private theorem read_at (G : Hash) (h : Header) (i : Fin 1024) :
    tape G h i.val = draw G (seedFrom G h) i := by
  unfold tape draw
  rfl

theorem folds (same : MatchesFold h v u (tape H h)) :
    Folded (problem h v u) (seedFrom H h) H :=
  reindex (problem h v u) H (seedFrom H h) (tape H h) (read_at H h) (as_action h v u _ same)

theorem main_path (e : Witness a s v u H h) (dim : s.size = h.a.capacity) :
    Rows.Canonical h.a s v u ∨ FConflict h.a s v u h.energy.sqrt := by
  have raw := e.eqs.source
  rw [← e.held] at raw
  rcases Rows.pathF_compare h.a s v u dim e.small raw with same|bad
  · left
    unfold Rows.Canonical
    rw [same]
    rfl
  · exact .inr bad

theorem response (e : Witness a s v u H h) (dim : s.size = h.a.capacity)
    (canon : Rows.Canonical h.a s v u) :
    MatchesFold h v u (tape H h) ∨ ZConflict h s v u (tape H h) h.energy.sqrt := by
  have room : 256*1024 ≤ s.size := by rw [dim];cases h.a <;> decide +kernel
  exact Rows.response_or_dispute h s v u (tape H h) room e.small e.prior.2.1
    (fun b => tape_valid H h b.val) e.len canon e.eqs

theorem resolve (e : Witness a s v u H h) (setup : s.size = a.capacity) :
    Local s v u H h ∨ Folded (problem h v u) (seedFrom H h) H := by
  have dim := setup.trans (congrArg Profile.capacity e.profile.symm)
  rcases e.main_path dim with same|hit
  · rcases e.response dim same with agree|hit
    · exact .inr (folds agree)
    · exact .inl (.inr hit)
  · exact .inl (.inl hit)

end Witness

end Cryptix.CertiAkita.Direct.Tail.Sign
