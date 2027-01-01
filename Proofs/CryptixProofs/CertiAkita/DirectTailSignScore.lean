import CryptixProofs.CertiAkita.DirectTailSignRows
import CryptixProofs.CertiAkita.DirectTailSignPrograms
import CryptixProofs.CertiAkita.DirectTailSignProblem

/-!
# Evidence on the selected physical domain

The seed comparison uses full input messages, and compares the
answers on the primary physical table. Specializing that table to
BLAKE2b-512 recovers the ordinary personalized hash predicate.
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
open Product.Physical
open ExtractMeter (Strategy)
open Meter (Cost)

def seedTag := "IX.Akita.PFold03".toUTF8

def sameDigest (H : Hash) (result : Option Pair.Output) :=
  ∃ l t : Space, l.personal = seedTag ∧ t.personal = seedTag ∧
    l.message ≠ t.message ∧ H l = H t ∧
    result = some (.digest seedTag l.message t.message)

theorem sameDigest_blake {out : Option Pair.Output} (hit : sameDigest blake out) :
    ∃ l t, out = some (.digest seedTag l t) ∧ Pair.HashHit seedTag l t := by
  obtain ⟨l,t,left,right,distinct,eq,result⟩ := hit
  refine ⟨l.message,t.message,result,rfl,distinct,?_⟩
  rwa [blake,blake,left,right] at eq

def oneScore (a : Profile) (s : Array F) : OneScore := fun _ => kernelResult a s
def twoRows (a : Profile) (s : Array F) : TwoScore := fun _ => kernelResult a s
def twoDigest : TwoScore := fun G => sameDigest (Pair.original G)
def combined (a : Profile) (s : Array F) : TwoScore := fun G out =>
  twoRows a s G out ∨ twoDigest G out

theorem found {a : Profile} {s : Array F} {xs : List Pair.Output}
    (pin : QuadSetup.Receipt a.capacity s) (win : ∃ o ∈ xs, RowScore a s o) :
    kernelResult a s (Pair.normalize (xs.find? (verifyRow a s))) := by
  obtain ⟨o,mem,hit⟩ := win
  cases test : xs.find? (verifyRow a s) with
  | none => exact False.elim (List.find?_eq_none.mp test o mem ((verifyRow_iff pin o).mpr hit))
  | some out => exact (verifyRow_kernel pin out).mp (List.find?_some test)

theorem pick_equiv {W : Type} (r : Route W) (w : W) {G H : Hash}
    (agree : ∀ z : Space, z.personal ≠ tag → G z = H z) :
    r.pick G w = r.pick H w := by
  simp only [Route.pick,Replay.choose,Before,prefix_congr r.front (r.input w) agree]

theorem seed_primary (h : Header) {G H : Hash}
    (agree : ∀ z : Space, z.personal ≠ tag → G z = H z) :
    seedFrom G h = seedFrom H h := by
  unfold seedFrom
  split
  · exact agree _ (by change seedTag ≠ tag;decide +kernel)
  · rfl

theorem fresh_table (H J : Hash) :
    ∀ z : Space, z.personal ≠ tag → OracleSplit.join region J H z = H z :=
  fun _ off => ite_eq_right off

end Cryptix.CertiAkita.Direct.Tail.Sign
