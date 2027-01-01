import CryptixProofs.CertiAkita.QuadPathFresh
import CryptixProofs.CertiAkita.QuadRound

/-!
# A challenge test over a recorded packet prefix

The public comparison and initial claim are functions of the seed
input, report input and their final binding digest. All prior round
values are recovered using the digest rows stored outside the
selected color. The terminal row is the only fresh argument of test.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE Balanced)
open LinkDigest (Seed)
open QuadRound (Target Cursor Hit beginAt step)
open QuadField (E)

set_option exponentiation.threshold 512

abbrev Policy := Seed → Bind → Digest64 → Option Target
abbrev Rows := Digest64 → Row

def rows (H : Full) (d : Digest64) : Row :=
  fun i => H (.inr (((),d),i))

def parse (m : Message) : Option (E × E) := do
  let a ← QuadField.read? m.body 0
  let b ← QuadField.read? m.body 32
  return (a,b)

def recover (L : Policy) (get : Rows) :
    List Key → Digest64 → Option (Target × Cursor)
  | [.bind b,.start a],d => (L a b d).map fun t => (t,beginAt t)
  | .step m :: ms,d => do
    let (t,s) ← recover L get ms m.prev
    let (a,b) ← parse m
    let r ← QuadDraw.draw? (get d 0)
    return (t,step s a b r)
  | _,_ => none

def checkRow (t : Target) (s : Cursor) (m : Message) (v : Row) :=
  ∃ a b r, parse m = some (a,b) ∧ QuadDraw.draw? (v 0) = some r ∧ Hit t s a b r

def test (L : Policy) (get : Rows) : List Key → Row → Prop
  | .step m :: ms,v =>
    ∃ t s, recover L get ms m.prev = some (t,s) ∧ checkRow t s m v
  | _,_ => False

def event (L : Policy) (p : Input) (H : Full) (i : ℕ) :=
  test L (rows H) (keys p H (i+1)) (rows H (state p H (i+1)))

def density : ℝ := 2 / 2^280

theorem density_pos : 0 < density := by unfold density; positivity

private theorem empty_rate {p : Row → Prop} (h : ∀ x, p x → False) : FractionLE p density :=
  (FractionLE.false.mono_left h).mono_right density_pos.le

theorem checkRow_rate (t : Target) (s : Cursor) (m : Message) :
    FractionLE (checkRow t s m) density := by
  cases h : parse m with
  | none =>
    refine empty_rate ?_
    rintro v ⟨a,b,r,read,_⟩
    rw [h] at read
    contradiction
  | some pair =>
    obtain ⟨a,b⟩ := pair
    apply ((QuadRound.hit_rate t s a b).comap (Balanced.eval (0 : Fin 1))).mono_left
    rintro v ⟨a',b',r,read,draw,bad⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans h))
    exact ⟨r,draw,bad⟩

theorem test_rate (L : Policy) (get : Rows) (ms : List Key) :
    FractionLE (test L get ms) density := by
  match ms with
  | [] | .start _ :: _ | .bind _ :: _ => exact empty_rate fun _ h => h
  | .step m :: tail =>
    cases h : recover L get tail m.prev with
    | none =>
      refine empty_rate ?_
      rintro v ⟨t,s,read,_⟩
      rw [h] at read
      contradiction
    | some pair =>
      obtain ⟨t,s⟩ := pair
      apply (checkRow_rate t s m).mono_left
      rintro v ⟨a,b,read,hit⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans h))
      exact hit

end Cryptix.CertiAkita.QuadPath
