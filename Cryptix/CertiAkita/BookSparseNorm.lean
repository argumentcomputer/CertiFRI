import Cryptix.CertiAkita.BookSparseChallenge

/-!
# Strict D64 selective-L2 predicate

The verifier evaluates all 32 odd frequencies on the fixed Q48
table. A coordinate has error radius 1 per coefficient unit, i.e.
53 for the (31,11) shell. The value 4 in the setup policy is an
upper bound on the table error. The decision uses the actual table
error 1. Both rejection and an indeterminate interval fail.

The theorem characterizes this integer check. The table's analytic
error bound and the support count from the external certificate
remain separate mathematical obligations.
-/

namespace Cryptix.CertiAkita.BookSparse

namespace Norm

/-- First half-period of BASE_COS from
akita-challenges/src/sampler/op_norm/static_base.rs.
The Rust full-period cosine and sine tables, in that order as
little-endian signed i64, have SHA-256
fd2c192c42aa43710ef7c9947d0d8626a5fc621b87912b28e19ccc52c45b826f.
Rounding is asymmetric, so both signs are included. -/
private def table : Array Int := #[
  281474976710656,281135927774059,280119597762857,278428435105064,
  276066513959653,273039524401542,269354758713710,265021093819447,
  260048969897066,254450365228603,248238767343085,241429140523889,
  234037889758477,226082821217338,217583099357370,208559200753021,
  199032864766430,189027041175396,178565834885358,167674447858561,
  156379118400326,144707057948671,132686385519576,120346059965811,
  107715810212517,94826063637631,81707872769660,68392840479422,
  54913043845964,41300956880066,27589372291508,13811322488556,
  0,-13811322488557,-27589372291509,-41300956880067,
  -54913043845965,-68392840479423,-81707872769661,-94826063637632,
  -107715810212518,-120346059965811,-132686385519577,-144707057948672,
  -156379118400327,-167674447858562,-178565834885359,-189027041175397,
  -199032864766431,-208559200753022,-217583099357371,-226082821217339,
  -234037889758478,-241429140523890,-248238767343086,-254450365228604,
  -260048969897067,-265021093819448,-269354758713711,-273039524401543,
  -276066513959654,-278428435105065,-280119597762858,-281135927774060,
  -281474976710656]

private theorem table_size : table.size = 65 := by decide +kernel

def cosine (t : Nat) : Int :=
  let i := t % 128
  table[min i (128-i)]'(by
    rw [table_size]
    by_cases h : i < 65
    · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) h
    · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega))

def sine (t : Nat) : Int := cosine (t + 96)

def evaluate (coeffs : Array Int) (k : Nat) : Int × Int := Id.run do
  let mut re : Int := 0
  let mut im : Int := 0
  for j in [0:coeffs.size] do
    let a := coeffs[j]?.getD 0
    if a != 0 then
      let t := (2*k+1)*j
      re := re + a * cosine t
      im := im + a * sine t
  return (re,im)

/-- Expanded exactly as in decide_frequency. -/
def upper (coeffs : Array Int) (k : Nat) : Nat :=
  let z := evaluate coeffs k
  let x := z.1.natAbs
  let y := z.2.natAbs
  x*x + y*y + 2*53*(x+y) + 2*53*53

def limit : Nat := 18*18*2^96

end Norm

def strict64 (c : Challenge) : Bool :=
  c.check selective &&
    (let coeffs := c.row.map Challenge.signed
     (List.range 32).all fun k => decide (Norm.upper coeffs k ≤ Norm.limit))

theorem strict64_iff (c : Challenge) :
    strict64 c = true ↔ c.Valid selective ∧
      ∀ k, k < 32 → Norm.upper (c.row.map Challenge.signed) k ≤ Norm.limit := by
  simp only [strict64,Bool.and_eq_true,Challenge.check_iff,List.all_eq_true,
    List.mem_range,decide_eq_true_eq]

end Cryptix.CertiAkita.BookSparse
