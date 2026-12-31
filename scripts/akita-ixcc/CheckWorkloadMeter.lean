import CheckWorkload

/-!
# Query and resource conditions of the two-body game

A fixed policy permits just one public statement. The commitment
condition therefore needs one declared grid. This does not show that
the grid represents the computation of the inner verifier.

The processor still needs a checked implementation and a separate
computational matrix bound at the stated prices.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Workload

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark (BatchBounds)
open Cryptix.CertiFRI.Qrom
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open QromBridge (Issue)
open Meter (Word Circuit Format Realization Cost)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

theorem assigned_iff (p : Policy) (s : FirstFold.Setup) (table : Public.Resolver) :
    Public.Assigned (allow p) s table ↔ p.cm = Fp128.commit s (table (scope p)) := by
  constructor
  · exact fun h => h (scope p) (decide_eq_true rfl)
  · intro committed st allowed
    cases (of_decide_eq_true allowed : st = scope p)
    exact committed

theorem assigned_grid (p : Policy) (s : FirstFold.Setup) (g : Grid)
    (commitment : p.cm = Fp128.commit s g) :
    Public.Assigned (allow p) s (fun _ => g) :=
  (assigned_iff p s _).mpr commitment

theorem assigned_exists (p : Policy) (s : FirstFold.Setup) :
    (∃ table, Public.Assigned (allow p) s table) ↔
      ∃ g : Grid, p.cm = Fp128.commit s g := by
  constructor
  · rintro ⟨table,assigned⟩
    exact ⟨table (scope p),(assigned_iff p s table).mp assigned⟩
  · rintro ⟨g,eq⟩
    exact ⟨_,assigned_grid p s g eq⟩

variable {p : Policy} {vk : ByteArray} {k : DecodedV7Key} {b : BatchBounds}
    {s : FirstFold.Setup} {n : ℕ} {table : Public.Resolver}
    {port : Game.portGame k b n} {issue : Word n → Issue}
    (M : Realization port (fun w => (issue w).packet) (Combined.extractor k.sys b s p.context table) 100)
    (A : Circuit (Game.Domain k b) Cryptix.CertiBlake2b.Digest64 (Word n))

theorem metered_limit (key : decodeV7Key vk = some k) (single : b.shards = 1) :
    (M.cost A).calls + Checked.usage k.sys b + 1 ≤ 2^64 ↔ A.calls ≤ available k.sys b := by
  rw [Combined.calls_eq,one_iff key single]

theorem fits_iff (cap : Cost) :
    (M.cost A).Fits cap ↔
      (A.portCost port).time + (M.plan.reserve 100).time ≤ cap.time ∧
      (A.portCost port).width ≤ cap.width ∧
      (M.plan.reserve 100).width ≤ cap.width ∧ A.calls + 100 ≤ cap.calls := by
  rw [Cost.Fits,M.cost_calls,Realization.cost,Cost.seq]
  simp only [max_le_iff,and_assoc]

theorem sufficient (key : decodeV7Key vk = some k) (declared : b.shards ≤ 4096)
    {cap : Cost} (fits : (M.cost A).Fits cap) (limit : cap.calls ≤ 2^63 + 100) :
    (M.cost A).calls + Checked.usage k.sys b + 1 ≤ 2^64 := by
  rw [Combined.calls_eq]
  have paid := fits.2.2
  rw [M.cost_calls] at paid
  exact reserve key declared (by omega)

/-- Apply the existing certificate at the exact one-shard ceiling,
including all v7 and APQ2 reservations. -/
theorem conditional (r : Root) (f : Form) (init : Cryptix.CertiFRI.P3.Digest64)
    (key : decodeV7Key vk = some k) (single : b.shards = 1)
    (prepared : Profile.prepared k.sys b = true)
    (checked : FixedKey.check (Profile.capped k.sys) b = true)
    (assigned : p.cm = Fp128.commit s (table (scope p)))
    {cap : Cost} (fits : (M.cost A).Fits cap) (calls : A.calls ≤ available k.sys b)
    (paid : Meter.Matrix.Limit port s cap (41/256 * Combined.share k.sys b A.calls)) :
    A.probability Qrom.xor (Game.failure p r f k b s init issue) ≤
      Combined.share k.sys b A.calls ∧ Combined.share k.sys b A.calls ≤ 1/2^128 :=
  (Game.estimates p r f k b s init prepared checked).2 n issue table port A M cap
    ((assigned_iff ..).mpr assigned) fits ((metered_limit M A key single).mpr calls) paid

end Ix.Cert.Akita.Binding.Direct.Workload
