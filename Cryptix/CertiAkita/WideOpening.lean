import Cryptix.CertiAkita.WideAir
import Cryptix.CertiAkita.Fp128

/-!
# Opening request derived from the transparent verifier AIR

This consumes the public statement, the packed commitment digest and
the AIR section. The output is a request for 20 quintic evaluations.
A separate PCS relation must still authenticate those exact values.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.WideAir

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Hop4Air

/-- Key and claim are chosen by the caller before reading the proof. -/
structure Public where
  key : Digest64
  claim : Digest64
  deriving DecidableEq, Repr

/-- Private witness data do not occur in the shape. The CPU worker
uses the production CDHZ25 ROM at all three supported trace heights. -/
structure Shape where
  tier : Hop3Tier
  macros : Nat
  steps : Nat
  scalarWords : Nat
  extensionWords : Nat
  deriving DecidableEq, Repr

def Shape.params (s : Shape) := hop3TierParams s.tier
def Shape.logN (s : Shape) := s.params.logNumRows
def Shape.words (s : Shape) := (s.macros + 4096) * 40

def Shape.nv? (s : Shape) : Option Nat :=
  [24,26,28,30].find? fun n => decide (s.words ≤ 2^n)

def Shape.valid (s : Shape) : Bool :=
  let rows := (s.macros + 4096) * 4
  0 < s.steps && s.steps ≤ s.macros &&
  s.scalarWords + s.extensionWords ≤ s.steps &&
  2^(s.logN - 1) < rows && rows ≤ 2^s.logN && s.nv?.isSome

def context (x : Public) (s : Shape) : ByteArray :=
  let p := hop3Cdhz25ProdConfig
  let bs := "ix/akita/wide/v1".toUTF8 ++ x.key.toBytes ++ x.claim.toBytes ++ p.progRomDigest64.toBytes
  [p.romLen, p.memSize, s.logN, s.macros, s.steps, s.scalarWords, s.extensionWords].foldl
    (fun acc n => pushU64LE acc n.toUInt64) bs

def layout? (ctx : ByteArray) : Option Shape := do
  guard (ctx.size == 264)
  let word := fun i => (TwoCursor.getU64LE ctx (208 + 8*i)).toNat
  let tier ← match word 2 with
    | 24 => some Hop3Tier.s1
    | 26 => some Hop3Tier.s5
    | 27 => some Hop3Tier.s8
    | _ => none
  let s : Shape := ⟨tier,word 3,word 4,word 5,word 6⟩
  return s

def shape? (x : Public) (ctx : ByteArray) : Option Shape :=
  (layout? ctx).filter fun s => s.valid && decide (context x s = ctx)

def entries (x : Public) := hop3SignedPubEntries hop3Cdhz25ProdConfig x.key x.claim

def replay (H : WhirHashOracle) (x : Public) (s : Shape) (air : ByteArray) :=
  verifyAirSectionTransparentWithSpec H evalAir evalLeaves s.params (context x s) (entries x) air

def bound (s : Shape) (root : Digest64) (o : OuterAirTransparentResult) : Bool :=
  decide (o.root0 = root ∧ o.zWhir.size = s.logN ∧ o.targets.size = 20)

/-- This function returns an opening obligation. An Option value on
its own does not establish a verified proof. -/
def requestWith (H : WhirHashOracle) (x : Public) (ctx : ByteArray)
    (root : Digest64) (air : ByteArray) : Option OuterAirTransparentResult := do
  let s ← shape? x ctx
  (replay H x s air).filter (bound s root)

def encode (o : OuterAirTransparentResult) : ByteArray :=
  (o.zWhir ++ o.targets).foldl GoldilocksExt5.pushBytes ByteArray.empty

theorem shape_valid {x : Public} {ctx : ByteArray} {s : Shape} (h : shape? x ctx = some s) :
    s.valid = true ∧ context x s = ctx := by
  exact (Bool.and_eq_true _ _).mp (Option.filter_eq_some_iff.mp h).2 |>.imp_right of_decide_eq_true

theorem request_iff (H : WhirHashOracle) (x : Public) (ctx : ByteArray) (root : Digest64)
    (air : ByteArray) (o : OuterAirTransparentResult) :
    requestWith H x ctx root air = some o ↔
    ∃ s, shape? x ctx = some s ∧ replay H x s air = some o ∧
      o.root0 = root ∧ o.zWhir.size = s.logN ∧ o.targets.size = 20 := by
  simp only [requestWith, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.filter_eq_some_iff, bound, decide_eq_true_eq]

end Cryptix.CertiAkita.WideAir
