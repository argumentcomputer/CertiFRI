import CryptixProofs.CertiAkita.DirectPairCheckRows

/-!
# Selecting already-produced pair evidence

The full check verifies the supplied setup against the deterministic
derivation. The pinned variant can reuse an existing receipt. Even
in the pinned variant each row must have the declared setup length
and an allowed shape. Digest evidence is independent of the setup.
-/

namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (F)
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)

def checkSetup (s : Array F) := decide (QuadSetup.derive? s.size = some s)

theorem checkSetup_iff (s : Array F) :
    checkSetup s = true ↔ QuadSetup.Receipt s.size s := by
  rw [checkSetup,decide_eq_true_eq,QuadSetup.receipt_iff]

theorem checkSetup_pin {n : ℕ} {s : Array F} (pin : QuadSetup.Receipt n s) :
    checkSetup s = true := by
  rw [checkSetup_iff,pin.size]
  exact pin

def checkBy (hash : ByteArray → ByteArray → Digest64) (s : Array F) (valid : Bool) : Output → Bool
  | .digest tag left right => checkHashBy hash tag left right
  | .row wide d n bound left right =>
    valid && decide (s.size = setupSize wide) && checkShape wide 8 d n bound &&
      Check.row s bound left right

def checkWith (s : Array F) (valid : Bool) : Output → Bool := checkBy hashWithPersonal s valid

def check (s : Array F) : Output → Bool := checkWith s (checkSetup s)

theorem check_iff (s : Array F) (out : Output) :
    check s out = true ↔ Score s 8 out := by
  cases out with
  | digest tag left right => exact checkHash_iff tag left right
  | row wide d n bound left right =>
    simp only [check,checkWith,checkBy,Bool.and_eq_true,checkSetup_iff,decide_eq_true_eq,
      checkShape_iff,Score,RowScore]
    constructor
    · rintro ⟨⟨⟨pin,size⟩,ok⟩,hit⟩
      have room := ok.room.trans_eq size.symm
      rw [size] at pin
      exact ⟨pin,ok,(Check.row_iff s bound left right room).mp hit⟩
    · rintro ⟨pin,ok,hit⟩
      have room := ok.room.trans_eq pin.size.symm
      exact ⟨⟨⟨(checkSetup_iff s).mp (checkSetup_pin pin),pin.size⟩,ok⟩,
        (Check.row_iff s bound left right room).mpr hit⟩

def pickBy (hash : ByteArray → ByteArray → Digest64) (s : Array F) (valid : Bool)
    (xs : List Output) : Option Output := xs.find? (checkBy hash s valid)

def pick (s : Array F) (xs : List Output) : Option Output :=
  pickBy hashWithPersonal s (checkSetup s) xs

theorem pick_some {s : Array F} {xs : List Output} {out : Output}
    (found : pick s xs = some out) : out ∈ xs ∧ Score s 8 out :=
  ⟨List.mem_of_find?_eq_some found,(check_iff s out).mp (List.find?_some found)⟩

theorem pick_iff (s : Array F) (xs : List Output) :
    (∃ out, pick s xs = some out ∧ Score s 8 out) ↔ ∃ out ∈ xs, Score s 8 out := by
  constructor
  · rintro ⟨out,found,_⟩
    exact ⟨out,pick_some found⟩
  · rintro ⟨out,member,ok⟩
    cases found : pick s xs with
    | none =>
      have absent := List.find?_eq_none.mp found out member
      exact False.elim (absent ((check_iff s out).mpr ok))
    | some candidate => exact ⟨candidate,rfl,(pick_some found).2⟩

def pickPinned (s : Array F) (xs : List Output) : Option Output :=
  pickBy hashWithPersonal s true xs

theorem pickPinned_eq {n : ℕ} {s : Array F} (pin : QuadSetup.Receipt n s) (xs : List Output) :
    pickPinned s xs = pick s xs := by
  rw [pickPinned,pick,checkSetup_pin pin]

theorem pickPinned_iff {n : ℕ} {s : Array F} (pin : QuadSetup.Receipt n s) (xs : List Output) :
    (∃ out, pickPinned s xs = some out ∧ Score s 8 out) ↔ ∃ out ∈ xs, Score s 8 out := by
  rw [pickPinned_eq pin,pick_iff]

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
