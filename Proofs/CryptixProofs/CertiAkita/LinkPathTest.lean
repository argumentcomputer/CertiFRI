import CryptixProofs.CertiAkita.LinkPathFresh
import CryptixProofs.CertiAkita.LinkDigestRate
import CryptixProofs.CertiAkita.LinkRound

/-!
# A challenge test over a recorded packet prefix

The public comparison and initial claim are functions of the seed
input, report input and their final binding digest. All prior round
values are recovered using the counter streams stored outside the
selected color. The terminal row is the only fresh argument of test.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open LinkDigest (Key Seed Bind Message Full Row)
open LinkRound (Target Cursor Hit beginAt step)
open Fp128 (F)

abbrev Policy := Seed → Bind → Digest64 → Option Target
abbrev Rows := Digest64 → Row

def rows (H : Full) (d : Digest64) : Row :=
  fun i => H (.inr (((),d),i))

def recover (L : Policy) (get : Rows) :
    List Key → Digest64 → Option (Target × Cursor)
  | [.bind b,.start a],d => (L a b d).map fun t => (t,beginAt t)
  | .step m :: ms,d => do
    let (t,s) ← recover L get ms m.prev
    let r ← LinkDigest.read (get d)
    return (t,step s m.c0 m.c2 r)
  | _,_ => none

def checkRow (t : Target) (s : Cursor) (m : Message) (v : Row) :=
  ∃ r, LinkDigest.read v = some r ∧ Hit t s m.c0 m.c2 r

def test (L : Policy) (get : Rows) : List Key → Row → Prop
  | .step m :: ms,v =>
    ∃ t s, recover L get ms m.prev = some (t,s) ∧ checkRow t s m v
  | _,_ => False

def event (L : Policy) (p : Input) (H : Full) (i : ℕ) :=
  test L (rows H) (keys p H (i+1)) (rows H (state p H (i+1)))

def density : ℝ := 32 / 2^128

theorem density_pos : 0 < density := by unfold density; positivity

theorem checkRow_rate (t : Target) (s : Cursor) (m : Message) :
    FractionLE (checkRow t s m) density := by
  obtain ⟨z,size,inside⟩ := LinkRound.hit_roots t s m.c0 m.c2
  have cnt : (z.toList.length : ℝ) ≤ 2 := by rw [Finset.length_toList]; exact_mod_cast size
  have h := FractionLE.exists_mem_list (p := fun x (v : Row) => LinkDigest.read v = some x)
    z.toList (fun i _ => LinkDigest.read_rate i)
  apply (h.mono_left (q := checkRow t s m) ?_).mono_right
  · refine (mul_le_mul_of_nonneg_right cnt (by positivity : (0:ℝ) ≤ 16/2^128)).trans ?_
    unfold density
    norm_num
  · rintro v ⟨r,read,bad⟩
    exact ⟨r,Finset.mem_toList.mpr (inside r bad),read⟩

private theorem empty_rate {p : Row → Prop} (h : ∀ x, p x → False) : FractionLE p density :=
  (FractionLE.false.mono_left h).mono_right density_pos.le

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

end Cryptix.CertiAkita.LinkPath
