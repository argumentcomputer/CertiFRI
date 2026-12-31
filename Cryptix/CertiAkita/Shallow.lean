import Cryptix.CertiAkita.ShellProfile
import Cryptix.CertiAkita.OuterGkr

/-!
# Shallow quadratic challenge plans

Pin a shell at every nonterminal and at the terminal. Each slot is
indexed independently under a link supplied by the surrounding protocol.
The dimension fixes the exact weight and bit width in version one.
Matrix shapes, response bounds and computational assumptions are separate.
-/

namespace Cryptix.CertiAkita.Shallow

open Cryptix.CertiBlake2b Fp128.UnitShell

inductive Plan where
  | one (root terminal : Profile)
  | two (root middle terminal : Profile)
  deriving DecidableEq, Repr

def Plan.levels : Plan → List Profile
  | .one r t => [r,t]
  | .two r m t => [r,m,t]

def Plan.depth (p : Plan) := p.levels.length - 1

theorem Plan.shallow (p : Plan) : p.depth = 1 ∨ p.depth = 2 := by
  cases p <;> simp [depth, levels]

abbrev Key (p : Plan) := Fin p.levels.length × Fin (2^64) × Digest64

def profile (p : Plan) (k : Key p) := p.levels.get k.1

/-- Two dedicated profile words denote the extension degree and
format version. A zero middle dimension denotes one nonterminal. -/
def dimensions : Plan → UInt64 × UInt64 × UInt64
  | .one r t => (r.d.toUInt64,0,t.d.toUInt64)
  | .two r m t => (r.d.toUInt64,m.d.toUInt64,t.d.toUInt64)

private theorem dimension_injective {x y : Profile} (h : x.d.toUInt64 = y.d.toUInt64) :
    x = y := by revert h; cases x <;> cases y <;> decide

theorem dimensions_injective {p p' : Plan} (h : dimensions p = dimensions p') : p = p' := by
  cases p <;> cases p' <;> simp only [dimensions, Prod.mk.injEq] at h
  · rw [dimension_injective h.1, dimension_injective h.2.2]
  · have z := h.2.1
    rename_i a b c
    cases b <;> contradiction
  · have z := h.2.1
    rename_i a b c d e
    cases b <;> contradiction
  · rw [dimension_injective h.1, dimension_injective h.2.1, dimension_injective h.2.2]

def header (p : Plan) (k : Key p) : Digest64 :=
  let ds := dimensions p
  ⟨1, 2, ds.1, ds.2.1, ds.2.2, k.1.val.toUInt64, UInt64.ofFin k.2.1, 0⟩

def input (p : Plan) (k : Key p) := (header p k).toBytes ++ k.2.2.toBytes

def personal := "Ix-Akita-Q2-SH01".toUTF8

theorem domain : personal.size = 16 ∧ personal ≠ OuterRound.personal := by decide +kernel

theorem input_plan {p p' : Plan} {x : Key p} {y : Key p'} (h : input p x = input p' y) :
    p = p' := by
  have e := Digest64.toBytes_injective (ByteArray.append_inj_left h
    (by rw [Digest64.toBytes_size, Digest64.toBytes_size]))
  exact dimensions_injective (congrArg (fun d => (d.w2,d.w3,d.w4)) e)

theorem input_injective (p : Plan) {x y : Key p} (h : input p x = input p y) : x = y := by
  have h1 := ByteArray.append_inj_left h (by rw [Digest64.toBytes_size, Digest64.toBytes_size])
  have e := Digest64.toBytes_injective h1
  rw [input, input, h1, ByteArray.append_right_inj] at h
  apply Prod.ext
  · have lim (i : Fin p.levels.length) : i.val < 2^64 :=
      Nat.lt_of_lt_of_le i.isLt (by cases p <;> simp [Plan.levels])
    have h5 := congrArg (fun d => d.w5.toNat) e
    apply Fin.ext
    simpa only [header, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (lim _)] using h5
  · apply Prod.ext
    · have h6 := congrArg (fun d => d.w6.toFin) e
      simpa only [header, UInt64.toFin_ofFin] using h6
    · exact Digest64.toBytes_injective h

def blake (p : Plan) (k : Key p) := hashWithPersonal personal (input p k)

def challenge (p : Plan) (k : Key p) := draw (profile p k) (blake p k)

theorem challenge_valid (p : Plan) (k : Key p) :
    Valid (profile p k).w (challenge p k) := draw_valid _ _

/-- GKR framing is implemented. The 120 evaluations, 20 targets and
AIR and shift round counts are the four-bank design assumptions. This
worksheet excludes all PCS and application envelope bytes. -/
def outerSubtotal (t : Nat) : Nat :=
  OuterGkr.byteSize (t+2) + (t-2) * OuterRound.Stage.air.size + 120*32 +
    t * OuterRound.Stage.shift.size + 20*32

theorem sizes :
    OuterGkr.byteSize 24 = 24752 ∧ outerSubtotal 22 = 34008 ∧
    outerSubtotal 24 = 38664 ∧ outerSubtotal 26 = 43648 ∧
    outerSubtotal 28 = 48960 ∧ outerSubtotal 32 = 60568 := by decide +kernel

theorem remaining_at_22 (other : Nat) :
    outerSubtotal 22 + other < 100000 ↔ other ≤ 65991 := by
  rw [sizes.2.1]
  omega

end Cryptix.CertiAkita.Shallow
