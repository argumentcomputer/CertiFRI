import CryptixProofs.CertiAkita.DirectTailSignProgramsTrace

/-!
# Wire coverage and resource reservations for the signed programs

Representability is unconditional, including the raw PFold03
messages and every rejected header. The reservations are those
of the supplied machines. Bounding an implementation by them also
requires its respective OneComputed or TwoComputed theorem.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (F)
open TraceLine (Hash)
open Product.Physical
open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)
open Replay (Route)
open OracleReplay (trace)

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (v u : W → Array F)

private theorem find_fits {xs : List Pair.Output} (ok : Pair.Wire.Covered xs)
    (check : Pair.Output → Bool) :
    Pair.Wire.Fits (Pair.normalize (xs.find? check)) := by
  rw [Pair.normalize_fits]
  cases found : xs.find? check with
  | none => trivial
  | some o => exact ok o (List.mem_of_find?_eq_some found)

theorem one_fits (w : W) (H : Hash) : Pair.Wire.Fits ((one r x s v u w).run H) := by
  cases ok : r.pick H w with
  | none =>
    rw [(one_miss r x s v u ok).1]
    trivial
  | some z =>
    rw [one_run r x s v u (selected_data r ok).1]
    exact find_fits (solo_fits x.profile s (v w) (u w) (cachedTape H z.h)) _

theorem two_miss_right {w t : W} {G : Pair.Joint} {h : Header}
    (left : r.pick (Pair.original G) w = some ⟨h,r.proof w⟩)
    (right : r.pick (Pair.original G) t = none) : (two r x s v u w t).run G = none := by
  rw [two,Pair.primary_run,onPrimary,run_next,select_hit r left,Option.bind_some,run_next,
    selectHeader_exact,← Route.pick,right]
  rfl

theorem two_fits (w t : W) (G : Pair.Joint) : Pair.Wire.Fits ((two r x s v u w t).run G) := by
  cases a : r.pick (Pair.original G) w with
  | none =>
    rw [(two_miss r x s v u a t).1]
    trivial
  | some z =>
    obtain ⟨left,_,len⟩ := selected_data r a
    cases b : r.pick (Pair.original G) t with
    | none =>
      rw [two_miss_right r x s v u left b]
      trivial
    | some y =>
      obtain ⟨right,_,len'⟩ := selected_data r b
      rw [two_run r x s v u left right]
      split
      · have fit : DigitCheck.limit ≤ Pair.Wire.message := by decide
        exact ⟨rfl,len.trans fit,len'.trans fit⟩
      · exact find_fits (twin_fits x.profile s (v w) (u w) (v t) (u t)) _

theorem one_code (w : W) (H : Hash) :
    ∃ y, Pair.witnessFormat.code ((one r x s v u w).run H) = some y :=
  (Pair.witness_representable _).mpr (one_fits r x s v u w H)

theorem two_code (w t : W) (G : Pair.Joint) :
    ∃ y, Pair.witnessFormat.code ((two r x s v u w t).run G) = some y :=
  (Pair.witness_representable _).mpr (two_fits r x s v u w t G)

open ExtractMeter (Strategy keyWidth)
open Meter (bits)

variable [Fintype W]

theorem one_bill (C : Strategy W) (E : Pair.Solo W) :
    (oneCost C E 1569).calls = C.calls + 1569 ∧
    (oneCost C E 1569).time = keyWidth + 512 + bits W + C.tape.length + bits W +
      (E.cpu.reserve 1569).time ∧
    (oneCost C E 1569).width = max (keyWidth + 512 + bits W) (E.cpu.reserve 1569).width :=
  one_resources C E 1569

theorem two_bill (C : Strategy W) (E : Pair.Engine W) :
    (twoCost C E 2998).calls = 2*C.calls + 2998 ∧
    (twoCost C E 2998).time = 2*(Pair.portWidth W + C.tape.length + bits W) +
      145 + C.calls*582 + (E.cpu.reserve 2998).time ∧
    (twoCost C E 2998).width = max (Pair.portWidth W + 145 + bits W)
      (E.cpu.reserve 2998).width :=
  two_resources C E 2998

theorem one_within {E : Pair.Solo W} (exec : OneComputed E (one r x s v u)) (C : Strategy W) :
    OneBounded C E 1569 (oneCost C E 1569) :=
  exec.bounded C (one_queries r x s v u)

theorem two_within {E : Pair.Engine W} (exec : TwoComputed E (two r x s v u)) (C : Strategy W) :
    TwoBounded C E 2998 (twoCost C E 2998) :=
  exec.bounded C (two_queries r x s v u)

end Cryptix.CertiAkita.Direct.Tail.Sign
