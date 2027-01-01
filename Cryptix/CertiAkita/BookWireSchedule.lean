import Cryptix.CertiAkita.Fp128Wire

/-!
# Public proof positions for three fp128_dense rows at Akita 3bb2915

The singleton rows have 28, 30 or 32 variables.
The enclosing Ix reader binds their full catalog digests. The positions
below are the proof atoms and nonces in the verifier's v8 context records.
There are no public values, challenges or work-check squeezes on this wire.
The final bounded byte group is handled by the terminal decoder.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookWire

open Fp128.Wire (Site)

inductive Profile where
  | nv32
  | nv30
  | nv28
  deriving Repr, DecidableEq

def Profile.nv : Profile → Nat
  | .nv32 => 32
  | .nv30 => 30
  | .nv28 => 28

def Profile.ofNv? (n : Nat) : Option Profile :=
  if n = 32 then some .nv32 else if n = 30 then some .nv30 else if n = 28 then some .nv28 else none

theorem Profile.ofNv?_iff (n : Nat) (p : Profile) :
    ofNv? n = some p ↔ n = p.nv := by
  by_cases h : n = 32
  · cases p <;> simp [ofNv?,h,nv]
  by_cases e : n = 30
  · cases p <;> simp [ofNv?,e,nv]
  cases p <;> simp [ofNv?,h,e,nv]

private def rounds (n degree work : Nat) : List Site :=
  (List.replicate n [Site.fields degree, .work work]).flatten

private def lastRounds (n : Nat) : List Site :=
  [.fields 1, .work 1, .work 1] ++ rounds n 3 2 ++ [.fields 1]

/-- The zero-atom group is still a protocol position. It occurs immediately
before the work nonce of the physical L2 check. -/
private def physical (n : Nat) : List Site :=
  [.fields 1, .fields 0, .work 1] ++ rounds n 5 3 ++ [.fields 1] ++ lastRounds n

/-- The two packing levels and initial reduced levels have one stage-1
sum-check and one stage-3 sum-check each. The two work widths below are
the low bytes of the details at families 115 and 106. -/
private def single (n foldWork nextFields mixWork : Nat) : List Site :=
  [.fields 16, .fold, .work foldWork, .fields nextFields, .work mixWork, .work 5, .work 3] ++
    rounds n 4 3 ++ lastRounds n

/-- In the 30- and 32-variable rows the 19-round level has two stage-1 sum-checks.
In the 28-variable row it already has a physical L2 check. -/
private def transition : Profile → List Site
  | .nv32 | .nv30 =>
    [.fields 16, .fold, .work 4, .fields 128, .work 7, .work 5, .work 3] ++
      rounds 19 4 3 ++ [.fields 4, .work 2] ++ rounds 19 4 3 ++ lastRounds 19
  | .nv28 =>
    [.fields 64, .fold, .work 5, .fields 128, .work 7, .work 5, .work 2] ++
      rounds 19 4 3 ++ [.fields 4, .work 2] ++ physical 19

private def norm (last : Bool) : List Site :=
  [.fields 64, .fold, .work (if last then 2 else 4)] ++
    (if last then [.fields 1280, .digest] else [.fields 64]) ++
    [.work 7, .work 5, .work (if last then 2 else 3)] ++
    rounds 17 2 2 ++ [.fields 2, .work 1] ++ rounds 17 4 3 ++
    [.fields 8, .work 3] ++ physical 17

/-- The last two nonterminal levels and the terminal are shared. The
1,280 transmitted `t` coefficients occur at the previous level, whereas
the 320 `e` coefficients occur in the terminal itself. -/
def levels : Profile → List (List Site)
  | .nv32 =>
    [single 28 10 16 11, single 24 8 16 10, single 21 6 16 7, single 20 5 16 7,
     transition .nv32, norm false, norm true, [.fields 320, .digest, .fold, .work 3]]
  | .nv30 =>
    [single 27 9 16 11, single 23 8 16 8, single 21 6 16 7, single 20 5 16 7,
     transition .nv30, norm false, norm true, [.fields 320, .digest, .fold, .work 3]]
  | .nv28 =>
    [single 26 9 16 11, single 23 7 16 8, single 21 6 64 7,
     transition .nv28, norm false, norm true, [.fields 320, .digest, .fold, .work 3]]

def sites (p : Profile) : List Site := (levels p).flatten

def levelCounts : Profile → List Nat
  | .nv32 => [123,107,95,91,127,155,156,4]
  | .nv30 => [119,103,95,91,127,155,156,4]
  | .nv28 => [115,103,95,131,155,156,4]

theorem levels_length (p : Profile) : (levels p).map List.length = levelCounts p := by
  cases p <;> rfl

def frameCount : Profile → Nat
  | .nv32 => 858
  | .nv30 => 850
  | .nv28 => 759

theorem sites_length (p : Profile) : (sites p).length = frameCount p := by
  have aux (ls : List (List Site)) : ls.flatten.length = (ls.map List.length).sum := by
    induction ls with
    | nil => rfl
    | cons l ls ih => simp [ih]
  rw [sites,aux,levels_length]
  cases p <;> rfl

end Cryptix.CertiAkita.BookWire
