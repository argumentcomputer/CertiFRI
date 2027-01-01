import CryptixProofs.CertiAkita.DirectSequenceQrom

/-!
# Full-width native input at the sequential proof boundary

Project the ordinary BLAKE2b byte reader into the same records used
by the range and line experiment. The theorem is conditional on the
native arithmetic callback and says nothing about a final opening.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Sequential

open DigitCheck (Edge Shape Ready Ticket Register localTo)
open TraceLine (Hash Claim)
open Reduction (Claims Pending)
open Qrom (Prover xor probability)
open LinkDigest (Space blake)
open OracleSplit (hide join)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

structure Public where
  pins : Native.Pins
  dimensions : Native.Layout
  heights : ByteArray
  expected : ByteArray
  statement : ByteArray
  row : ByteArray

def Public.input (v : Public) :=
  Native.input? v.pins v.dimensions v.heights v.expected v.statement v.row

def Public.native (v : Public) (front : Front) (p : Packet) :=
  Native.derive? front v.pins v.dimensions v.heights v.expected v.statement v.row
    p.cm p.arithmetic p.first p.second p.line

theorem native_blake {v : Public} {p : Packet} (pin : v.input = some p.x) (front : Front) :
    execute (concrete front) p blake = v.native front p := by
  unfold Public.input at pin
  rw [execute_blake,Public.native,Native.derive?,pin]
  rfl

theorem checkEnv_iff {v : Public} {p : Packet} (pin : v.input = some p.x)
    (front : Front) (c : Claim) :
    v.native front p = some c ↔ ∃ r, Ran (concrete front) p blake r ∧ r.output = c := by
  rw [← native_blake pin,ran_iff]

theorem scope {v : Public} {p : Packet} (pin : v.input = some p.x)
    {front : Front} {r : Record} (ok : Ran (concrete front) p blake r) :
    p.x.profile = v.pins.profile ∧ p.x.live = v.dimensions.live ∧
    p.x.context = Native.context v.pins p.x.binding.statement v.dimensions v.heights ∧
    p.x.binding.vkAuth = v.pins.vkAuth ∧ v.statement.size = 197 ∧
    p.x.binding.statement = Cryptix.B2M16.root v.statement ∧
    v.expected = p.x.binding.statement.toBytes ∧ v.row = leafWire p.x.binding.statement ∧
    p.x.binding.claims = Cryptix.CertiBlake2b.hashWithPersonal claimTag v.row ∧
    p.cm.size + p.arithmetic.size + p.first.size + p.second.size + p.x.profile.heights +
      p.line.size = TraceLine.subtotal v.pins.profile := by
  obtain ⟨_,_,bound,profile,live,_,ctx,_⟩ := Native.input_exact pin
  have result := ran_iff.mpr ⟨r,ok,rfl⟩
  rw [execute_blake] at result
  obtain ⟨length,vk,stmt,out,row,_,digest,_⟩ := TraceLine.checkEnv_exact bound result
  have arith : p.x.arithmeticSize = Budget.arithmetic p.x.profile := by
    rw [profile,← Native.arithmetic_eq]
    exact (Native.input_exact pin).2.2.2.2.2.1
  refine ⟨profile,live,ctx,Digest64.toBytes_injective vk,length,stmt,out,row,digest,?_⟩
  exact (TraceLine.allowance (rest:=0) arith result).1.trans (congrArg TraceLine.subtotal profile)

/-- The packet may be selected after quantum queries. The public
role is fixed externally. The three local prices are simultaneous,
and the unpriced event is on the same successful executions. -/
theorem native_reduction {W : Type} [Fintype W] (v : Public) (front : Front)
    (B : Book) (input : W → Packet) (A : Prover Space Digest64 W) (Q : ℕ)
    (later : W → Hash → Claim → Prop) :
    probability A xor Q (fun w H => ∃ r, Ran (concrete front) (input w) H r ∧
      (v.input = some (input w).x ∧ later w H r.output) ∧ ¬Conclusions B H r) ≤
    probability A xor Q (fun w H => ∃ r, Ran (concrete front) (input w) H r ∧
      (v.input = some (input w).x ∧ later w H r.output) ∧ ¬Owed B H r) + price Q :=
  reduction (concrete front) B input A Q
    (fun w H c => v.input = some (input w).x ∧ later w H c)

/-- Success-path range draws, including the two beta draws per fold,
and one query for the line. Excludes product and arithmetic draws. -/
def probes (a : Profile) :=
  3*Reduction.dimension a+2 + (3*Second.variables a+2) + 1

theorem probes_le : probes .a26 = 146 ∧ probes .a27 = 146 ∧ probes .c30 = 152 := by
  decide +kernel

/-- Replacing the old package ID adds one compression block for C
and none for A in the root call. -/
theorem native_root_blocks (a : Profile) :
    Budget.blocks [144,232,Budget.context a + 32,256] = 11 := by cases a <;> decide +kernel

end Cryptix.CertiAkita.Direct.Sequential
