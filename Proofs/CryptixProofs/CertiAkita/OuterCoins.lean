import Cryptix.CertiAkita.OuterGkr
import CryptixProofs.CertiAkita.OuterRound

/-!
# Work-gated GKR challenges for the opt-in V2 profile

Two distinct nodes can mix to the same scalar at at most one point.
The same holds for two distinct pairs that fold to the same node.
All comparisons are fixed before drawing the 512-bit answer. The rate
counts the work and canonical decoding checks on that same answer.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)

def mixMark (a b : Node) (z : Digest64) : Prop :=
  ∃ r, OuterRound.draw? z = some r ∧ a ≠ b ∧ mix r a = mix r b

def pairMark (a b c d : Node) (z : Digest64) : Prop :=
  ∃ r, OuterRound.draw? z = some r ∧ (a ≠ c ∨ b ≠ d) ∧ foldPair r a b = foldPair r c d

def quadMark (a b c d a' b' c' d' : Node) (z : Digest64) : Prop :=
  ∃ r, OuterRound.draw? z = some r ∧ ((a ≠ a' ∨ b ≠ b') ∨ (c ≠ c' ∨ d ≠ d')) ∧
    foldPair r a b = foldPair r a' b' ∧ foldPair r c d = foldPair r c' d'

private theorem node_eq {a b : Node} (num : a.num = b.num) (den : a.den = b.den) :
    a = b := by
  cases a; cases b; congr

private theorem affine_eq {r s a b c d : Ext} (ne : r ≠ s)
    (hr : a + r*b = c + r*d) (hs : a + s*b = c + s*d) : a = c ∧ b = d := by
  have h : (r-s) * (b-d) = 0 := by
    calc
      _ = (a + r*b - (c + r*d)) - (a + s*b - (c + s*d)) := by ring
      _ = _ := by rw [hr, hs, sub_self, sub_self, sub_self]
  have eq := sub_eq_zero.mp ((_root_.mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne))
  rw [eq] at hr
  exact ⟨add_right_cancel hr, eq⟩

private theorem endpoints {r s a b c d : Ext} (ne : r ≠ s)
    (hr : (1-r)*a + r*b = (1-r)*c + r*d)
    (hs : (1-s)*a + s*b = (1-s)*c + s*d) : a = c ∧ b = d := by
  have line (x y t : Ext) : (1-t)*x + t*y = x + t*(y-x) := by ring
  simp only [line] at hr hs
  obtain ⟨left, slope⟩ := affine_eq ne hr hs
  rw [left] at slope
  exact ⟨left, sub_left_injective slope⟩

/-- Use the common five-root budget of the outer chain. The affine
comparisons themselves need at most one root. -/
private theorem unique_rate (P : Ext → Prop) (unique : ∀ r s, P r → P s → r = s) :
    FractionLE (fun z => ∃ r, OuterRound.draw? z = some r ∧ P r) (5 / 2^268) := by
  by_cases someRoot : ∃ t, P t
  · obtain ⟨t, ht⟩ := someRoot
    have rate := OuterRound.draw_rate {t} 5 (by simp)
    rw [Nat.cast_ofNat] at rate
    exact rate.mono_left fun _ ⟨r, draw, hr⟩ =>
      ⟨r, draw, Finset.mem_singleton.mpr (unique r t hr ht)⟩
  · refine (FractionLE.false.mono_right (by positivity)).mono_left ?_
    exact fun _ ⟨r, _, hr⟩ => someRoot ⟨r, hr⟩

theorem mixMark_rate (a b : Node) : FractionLE (mixMark a b) (5 / 2^268) := by
  refine unique_rate (fun r => a ≠ b ∧ mix r a = mix r b) ?_
  rintro r s ⟨wrong, hr⟩ ⟨_, hs⟩
  by_contra ne
  obtain ⟨num, den⟩ := affine_eq ne hr hs
  exact wrong (node_eq num den)

theorem pairMark_rate (a b c d : Node) : FractionLE (pairMark a b c d) (5 / 2^268) := by
  refine unique_rate (fun r => (a ≠ c ∨ b ≠ d) ∧ foldPair r a b = foldPair r c d) ?_
  rintro r s ⟨wrong, hr⟩ ⟨_, hs⟩
  by_contra ne
  obtain ⟨na, nb⟩ := endpoints ne (congrArg Node.num hr) (congrArg Node.num hs)
  obtain ⟨da, db⟩ := endpoints ne (congrArg Node.den hr) (congrArg Node.den hs)
  exact wrong.elim (fun h => h (node_eq na da)) (fun h => h (node_eq nb db))

/-- A fixed wrong pair witnesses any simultaneous agreement. Choosing
it before the draw avoids a union bound over the two pairs. -/
theorem quadMark_rate (a b c d a' b' c' d' : Node) :
    FractionLE (quadMark a b c d a' b' c' d') (5 / 2^268) := by
  by_cases left : a ≠ a' ∨ b ≠ b'
  · exact (pairMark_rate a b a' b').mono_left fun _ ⟨r, draw, _, eq, _⟩ =>
      ⟨r, draw, left, eq⟩
  · exact (pairMark_rate c d c' d').mono_left fun _ ⟨r, draw, wrong, _, eq⟩ =>
      ⟨r, draw, wrong.resolve_left left, eq⟩

end Cryptix.CertiAkita.OuterGkr.V2
