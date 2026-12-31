import CryptixProofs.CertiAkita.V7PhysicalQuery

/-!
# Bounded contiguous reads at the physical oracle

A single field draw needs at most one absorb call and forty squeeze
calls. The same accounting works for any bounded sequential reader.
It includes the buffer already available at entry and the counter
increment after a refill. Every call uses the full physical key.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp
open Cryptix.CertiFRI.P3.HonestRunOracle
open V7Sample

variable {α : Type} {n : ℕ} {c : V7Challenger}

/-- Bound for a run of at most n reads without intervening absorption. -/
def budget (c : V7Challenger) (n : ℕ) :=
  if c.pending.size == 0 then (n - (c.outWords.size - c.outPos) + 7) / 8
  else (n + 7) / 8 + 1

theorem budget_le (c : V7Challenger) (n : ℕ) : budget c n ≤ (n+7)/8+1 := by
  unfold budget
  split <;> omega

private theorem refill_bound {f : V7Challenger × UInt64 → Comp α} (clear : c.pending.size = 0)
    (bound : ∀ p, (f p).QueryBound (budget p.1 n)) :
    ((refill c).bind f).QueryBound ((n+1+7)/8) := by
  have e : (n+1+7)/8 = (n-7+7)/8+1 := by omega
  rw [e,refill,queryBind_bind,queryBound_queryBind_succ]
  intro d
  let ws := digest64Words d
  let t := { c with squeezeCtr := c.squeezeCtr+1, outWords := ws, outPos := 1 }
  have same : budget t n = (n-7+7)/8 := by
    unfold budget
    simp only [t,clear,BEq.rfl,ite_true]
    rfl
  rw [← same]
  exact bound (t,ws.getD 0 0)

theorem word_bind_bound {f : V7Challenger × UInt64 → Comp α} (c : V7Challenger)
    (bound : ∀ p, (f p).QueryBound (budget p.1 n)) :
    ((word c).bind f).QueryBound (budget c (n+1)) := by
  rw [word,bind_assoc,flush]
  split
  · next clear =>
    rw [budget,ite_eq_left clear,pure_bind,take]
    split
    · next inside =>
      let t := { c with outPos := c.outPos+1 }
      have same : (n+1 - (c.outWords.size - c.outPos) + 7) / 8 = budget t n := by
        rw [budget,ite_eq_left clear]
        dsimp only [t]
        omega
      rw [same]
      exact bound _
    · next outside =>
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt outside),Nat.sub_zero]
      exact refill_bound (beq_iff_eq.mp clear) bound
  · next pending =>
    rw [budget,ite_eq_right pending,queryBind_bind,queryBound_queryBind_succ]
    intro y
    let t := { c with
      state := y, round := c.round+1, pending := ByteArray.empty
      squeezeCtr := 0, outWords := #[], outPos := 8 }
    change ((take t).bind f).QueryBound _
    rw [take,dite_eq_right (by decide : ¬ 8 < (#[] : Array UInt64).size)]
    exact refill_bound (c := t) rfl bound

/-- The reader is used only under a `Within` certificate, which excludes
the observation constructor. The rejection result is retained. -/
def scan : Rd (Option α) → V7Challenger → Comp (V7Challenger × Option α)
  | .done a,c => .pure (c,a)
  | .read k,c => (word c).bind fun p => scan (k p.2) p.1
  | .absorb _ _,c => .pure (c,none)

variable {r : Rd (Option α)}

theorem scan_bound (h : Within n r) (c : V7Challenger) :
    (scan r c).QueryBound (budget c n) := by
  induction h generalizing c with
  | done => exact queryBound_pure _ _
  | read k ih =>
    rw [scan]
    exact word_bind_bound c (fun p => ih p.2 p.1)

theorem scan_eq (h : Within n r) (tags : Tagged c) :
    drive r c = some ((scan r c).run concrete) ∧ Tagged ((scan r c).run concrete).1 := by
  induction h generalizing c with
  | done => exact ⟨rfl,tags⟩
  | read k ih =>
    rw [drive,scan,run_bind,word_eq tags]
    exact ih _ tags.word

def extensionCall (c : V7Challenger) := scan (extension 64) c

theorem extension_bound (c : V7Challenger) : (extensionCall c).QueryBound 41 :=
  (scan_bound (V7Sample.extension_bound 64) c).mono (budget_le c (5*64))

theorem extension_eq (tags : Tagged c) :
    (extensionCall c).run concrete = V7Challenger.sampleExt5Aux 64 c := by
  have ok := (scan_eq (V7Sample.extension_bound 64) tags).1
  rw [drive_extension] at ok
  exact (Option.some.inj ok).symm

theorem Tagged.extension (tags : Tagged c) : Tagged (V7Challenger.sampleExt5Aux 64 c).1 := by
  rw [← extension_eq tags]
  exact (scan_eq (V7Sample.extension_bound 64) tags).2

end Cryptix.CertiAkita.V7.Physical
