import CryptixProofs.CertiAkita.DirectExtractMeterGame
import CryptixProofs.CertiAkita.MeterRealization

/-!
# Operational time and oracle reservation for a direct reduction

One classically fetched old answer is shared by the entire refreshed
quantum suffix and the subsequent recorded bit program. Key selection
and packet assembly use fixed encodings chosen before the strategy.
The computational hypothesis is a limit on outputs of programs at
their actual resource budget. This does not supply a witness algorithm,
a hard problem instance, or an approved p275 parameter certificate.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractMeter

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open scoped Classical

open Meter (Format Plan Script Realization)
open Qrom.Reprogram (Slot)
open Cryptix.CertiAkita.Direct.Sequential (Book Packet Public)
open TraceLine (Claim)

variable {W Z : Type} [Fintype W]

theorem digest_bits : Meter.bits Digest64 = 512 := by
  rw [Meter.bits,Qrom.digest_card,Nat.clog_pow _ _ (by decide)]

/-- The measured work, the command bus and the reversible comparator
all use the same physical bit ordering. -/
structure Compatible (R : Reader W) (F : Format Space Digest64 W Z) : Prop where
  width : F.keyWidth = keyWidth
  key : ∀ x i, F.key x (Fin.cast width.symm i) = encode x i
  answer : ∀ d (i : Fin 8 × Fin 64),
    F.answer d (Fin.cast digest_bits.symm (finProdFinEquiv i)) = bit d i
  work : F.work = R.work

def response (H : Hash) (x : Space) (d : Digest64) : Hash :=
  fun k => (query H (fetch H x d) k Digest64.zero).1

theorem response_eq (H : Hash) (x : Space) (d : Digest64) :
    response H x d = Function.update H x d := by
  funext k
  rw [response,query_exact]
  exact Qrom.xor_blank _

/-- Each enabled postprocessing bus call is charged for its oracle
and both comparison passes plus the two digest banks. The original
command time is retained for memory traffic and recording the log.
The key, digest ports and scratch remain allocated during this phase. -/
def padded (c : Cost) : Cost :=
  ⟨c.time + c.calls * refreshTicks keyWidth,
    c.width + keyWidth + (keyWidth+1) + 2*512,c.calls⟩

private theorem pad_mono {a b : Cost} (h : a.Fits b) (n ticks : ℕ) :
    Cost.Fits ⟨a.time + a.calls*ticks,a.width + n + (n+1) + 2*512,a.calls⟩
      ⟨b.time + b.calls*ticks,b.width + n + (n+1) + 2*512,b.calls⟩ := by
  obtain ⟨time,width,calls⟩ := h
  exact ⟨Nat.add_le_add time (Nat.mul_le_mul_right ticks calls),by dsimp;omega,calls⟩

theorem padded_mono {a b : Cost} (h : a.Fits b) : (padded a).Fits (padded b) :=
  pad_mono h keyWidth (refreshTicks keyWidth)

variable {F : Format Space Digest64 W Z} {packet : W → ByteArray}
    {process : Script Space Digest64 Z} {N : ℕ}

def bill (R : Reader W) (A : Strategy W) (p : Plan F) (n : ℕ) : Cost :=
  (reserve R A).seq (padded (p.reserve n))

theorem bill_calls (R : Reader W) (A : Strategy W) (p : Plan F) (n : ℕ) :
    (bill R A p n).calls = 1 + A.calls + n := by
  change 1+A.calls+(0+n) = _
  rw [Nat.zero_add]

def Within (R : Reader W) (A : Strategy W) (p : Plan F) (cap : Cost) : Prop :=
  Compatible R F ∧ ∃ n, ∀ (z : Slot A.calls) (w : W) (H : Hash) (x : Space) (d : Digest64),
    ∃ t, p.run w (response H x d) = some t ∧ t.log.length ≤ n ∧
      ((charged R A z).seq (padded (p.actual n t))).Fits cap

theorem within (R : Reader W) (A : Strategy W) (M : Realization F packet process N)
    (format : Compatible R F) : Within R A M.plan (bill R A M.plan N) := by
  refine ⟨format,N,?_⟩
  intro z w H x d
  obtain ⟨t,run,log,_⟩ := M.executes w (response H x d)
  have len : t.log.length ≤ N := by
    rw [log]
    exact OracleReplay.trace_length_le _ _ (M.bounded _)
  exact ⟨t,run,len,Cost.Fits.seq (fits R A z) (padded_mono (M.plan.fits run len))⟩

theorem charged_trace (R : Reader W) (A : Strategy W) (M : Realization F packet process N)
    (z : Slot A.calls) (w : W) (H : Hash) (x : Space) (d : Digest64) :
    ∃ t, M.plan.run w (response H x d) = some t ∧
      t.log = OracleReplay.trace (Function.update H x d) (process (packet w)) ∧
      M.plan.returns t ((process (packet w)).run (Function.update H x d)) ∧
      t.ticks = M.plan.code.length + t.log.length * Meter.ioTicks F.keyWidth Digest64 ∧
      ((charged R A z).seq (padded (M.plan.actual N t))).calls = 1 + A.calls + t.log.length ∧
      ((charged R A z).seq (padded (M.plan.actual N t))).Fits (bill R A M.plan N) := by
  rw [response_eq]
  obtain ⟨t,run,log,out,ticks,_,_⟩ := M.charged A w (Function.update H x d)
  have len : t.log.length ≤ N := by
    rw [log]
    exact OracleReplay.trace_length_le _ _ (M.bounded _)
  refine ⟨t,run,log,out,ticks,?_,Cost.Fits.seq (fits R A z) (padded_mono (M.plan.fits run len))⟩
  rw [Cost.seq,query_exact_cost]
  change 1 + A.calls + (0 + t.log.length) = _
  rw [Nat.zero_add]

/-- For a fixed public witness encoding and external scoring relation,
bound all allowed processors, including lookup work and active calls. -/
def Limit (F : Format Space Digest64 W Z) (score : Z → Prop) (adv : Cost → ℝ) :=
  ∀ (R : Reader W) (A : Strategy W) (p : Plan F) (cap : Cost),
    Within R A p cap → success R A (p.success score) ≤ adv cap

theorem native_bound (v : Public) (f : Front) (B : Book) (input : W → Packet)
    (later : W → Hash → Claim → Prop) (R : Reader W) (A : Strategy W)
    (M : Realization F packet process N) (format : Compatible R F)
    (score : Z → Prop) (adv : Cost → ℝ)
    (convert : ∀ w H, pending v f B input later w H → score ((process (packet w)).run H))
    (paid : Limit F score adv) :
    A.probability Qrom.xor (wrong v f B input later) ≤
      loss A * adv (bill R A M.plan N) + Sequential.price A.calls := by
  apply (native v f B input later R A).trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) le_rfl
  refine le_trans ?_ (paid R A M.plan _ (within R A M format))
  exact success_mono R A fun w H h => (M.success_iff score w H).mpr (convert w H h)

end Cryptix.CertiAkita.Direct.ExtractMeter
