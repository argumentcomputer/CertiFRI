import CryptixProofs.CertiAkita.DirectTailProgramCore
import CryptixProofs.CertiAkita.DirectSignedStable

/-!
# Stability of the physical prefix off the packed-tail product tag

Both signed tapes, both range and product executions, and the final
trace-line query ignore the new tail product addresses. The resulting
equality covers rejection and success on arbitrary input packets.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open TraceLine (Hash)
open LinkDigest (Space)
open DigitCheck (Edge Ticket)
open Product (ShellTape signedRegion region_tag pipeline process₁ process₂)
open Product.Physical (tape view reader frozen)
open Cryptix.CertiAkita.Direct.Sequential (Packet afterFirst afterSecond outside start last)

variable {G H : Hash}

private theorem tape_same (same : ∀ z : Space, z.personal ≠ tag → G z = H z) :
    tape G = tape H := by
  apply congrArg ShellTape.ofHash
  funext z
  unfold view
  split
  · next active =>
    obtain ⟨e,whereAt⟩ := active
    apply same
    rw [whereAt]
    cases e <;> decide +kernel
  · rfl

private theorem range_same (same : ∀ z : Space, z.personal ≠ tag → G z = H z)
    {e : Edge} (t : Ticket e) : t.verify.run G = t.verify.run H := by
  apply Sequential.local_run
  intro z here
  apply same
  rcases here.1 with h|h <;> rw [h] <;> decide +kernel

private theorem trace_same (same : ∀ z : Space, z.personal ≠ tag → G z = H z)
    (t : TraceLine.Ticket) : t.replay G = t.replay H := by
  have off : t.addr.personal ≠ tag := by
    change TraceLine.tag ≠ tag
    decide +kernel
  rw [TraceLine.Ticket.replay,TraceLine.Ticket.replay,same t.addr off]

section
variable {κ : Type} [ShellTape κ]

private theorem product_same (same : ∀ z : Space, z.personal ≠ tag → G z = H z)
    (r : Product.Request) : r.run.run (outside G) = r.run.run (outside H) := by
  rw [Product.Request.run,Product.unmasked,Product.unmasked]
  apply Product.run_local
  intro z here
  apply same
  rw [region_tag here]
  decide +kernel

private theorem last_same (front : Front) (b : Packet)
    (same : ∀ z : Space, z.personal ≠ tag → G z = H z) :
    last (pipeline front) b G = last (pipeline front) b H := by
  have beginEq : start (pipeline front) b G = start (pipeline front) b H := rfl
  have left : afterFirst (pipeline front) b G = afterFirst (pipeline front) b H := by
    funext h
    simp only [afterFirst,pipeline,range_same same,process₁,product_same same]
  have right : afterSecond (pipeline front) b G = afterSecond (pipeline front) b H := by
    funext h
    simp only [afterSecond,pipeline,range_same same,process₂,product_same same]
  simp only [last,Sequential.second,Sequential.middle,Sequential.first,beginEq,left,right]

end

theorem prefix_congr (front : Front) (b : Packet)
    (same : ∀ z : Space, z.personal ≠ tag → G z = H z) :
    Sequential.execute (reader front) b G = Sequential.execute (reader front) b H := by
  have stable : last (reader front) b G = last (reader front) b H := by
    rw [Product.Physical.last_eq,Product.Physical.last_eq,frozen,frozen,tape_same same]
    exact @last_same G H _ (tape H) front b same
  simp only [Sequential.execute,stable,trace_same same]

theorem prefix_stable (front : Front) (b : Packet) (H : Hash) :
    Sequential.execute (reader front) b (OracleSplit.hide (fun z => z.personal = tag) H) =
      Sequential.execute (reader front) b H :=
  prefix_congr front b fun _ off => OracleSplit.outside _ off H

end Cryptix.CertiAkita.Direct.Tail.Replay
