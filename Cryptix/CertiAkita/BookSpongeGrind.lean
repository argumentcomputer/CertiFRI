import Cryptix.CertiAkita.BookSpongeCore
import Cryptix.CertiAkita.Fp128Wire

/-!
# Proof of work over a Jolt duplex channel

A positive difficulty consumes a nonce as one little-endian u64
and checks the low bits of eight squeezed bytes. The canonical
LEB128 nonce on the wire is supplied separately by the caller.
All failures return none, without a resumable transcript state.
-/

namespace Cryptix.CertiAkita.BookSponge

def maxWorkBits : Nat := 57

/-- The zero-difficulty step has no nonce on the wire and leaves the
state unchanged. The numerical API uses zero as its omitted nonce. -/
def checkGrind? (s : State) (bits nonce : Nat) : Option State :=
  if bits = 0 then
    if nonce = 0 then some s else none
  else if bits > maxWorkBits then none
  else if nonce < 2^(bits+7) then
    let check := squeeze (absorb s (Fp128.le 8 nonce)) 8
    if (CertiBlake2b.word64 check.1 0).toNat % 2^bits = 0 then some check.2 else none
  else none

/-- Check a separately supplied public nonce, distinguishing an
omitted nonce from a present zero. -/
def checkPublicGrind? (s : State) (bits : Nat) (nonce : Option Nat) : Option State :=
  match nonce with
  | none => if bits = 0 then some s else none
  | some n => if bits = 0 then none else checkGrind? s bits n

/-- The bytes must encode exactly one canonical, in-range nonce for
positive difficulty, or be empty for a skipped step. -/
def verifyGrind? (s : State) (bits : Nat) (encoded : ByteArray) : Option State := do
  if bits = 0 then
    if encoded.size = 0 then return s
    return ← none
  if bits > maxWorkBits then return ← none
  let (nonce,stop) ← Fp128.Wire.readNonce encoded 0 (bits+7)
  if stop != encoded.size then return ← none
  checkGrind? s bits nonce

private def search (s : State) (bits : Nat) : Nat → Nat → Option (Nat × State)
  | 0, _ => none
  | fuel+1, nonce =>
    match checkGrind? s bits nonce with
    | some t => some (nonce,t)
    | none => search s bits fuel (nonce+1)

/-- Scan nonces in ascending order from the unchanged pre-grind
state. The returned state has already consumed the check word. -/
def grind? (s : State) (bits : Nat) : Option (Nat × State) :=
  if bits ≤ maxWorkBits then
    search s bits (if bits = 0 then 1 else 2^(bits+7)) 0
  else none

private theorem search_sound (s : State) (bits fuel start nonce : Nat) (t : State)
    (h : search s bits fuel start = some (nonce,t)) :
    checkGrind? s bits nonce = some t ∧ start ≤ nonce ∧
      ∀ n, start ≤ n → n < nonce → checkGrind? s bits n = none := by
  induction fuel generalizing start with
  | zero => contradiction
  | succ fuel ih =>
    cases check : checkGrind? s bits start with
    | some nextState =>
      simp only [search,check,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨check,Nat.le_refl _,by intros; omega⟩
    | none =>
      simp only [search,check] at h
      obtain ⟨ok,le,prior⟩ := ih (start+1) h
      refine ⟨ok,by omega,?_⟩
      intro n lower upper
      by_cases eq : n = start
      · subst n
        exact check
      · exact prior n (by omega) upper

theorem grind_sound {s t : State} {bits nonce : Nat} (h : grind? s bits = some (nonce,t)) :
    checkGrind? s bits nonce = some t ∧ ∀ n < nonce, checkGrind? s bits n = none := by
  unfold grind? at h
  split at h
  · obtain ⟨ok,_,prior⟩ := search_sound s bits _ 0 nonce t h
    exact ⟨ok,fun n => prior n (Nat.zero_le _)⟩
  · contradiction

theorem check_zero (s : State) : checkGrind? s 0 0 = some s := rfl
theorem verify_zero (s : State) : verifyGrind? s 0 .empty = some s := rfl
theorem grind_zero (s : State) : grind? s 0 = some (0,s) := rfl

end Cryptix.CertiAkita.BookSponge
