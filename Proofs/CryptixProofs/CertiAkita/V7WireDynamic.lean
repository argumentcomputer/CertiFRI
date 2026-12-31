import CryptixProofs.CertiAkita.V7WirePrice
import CryptixProofs.CertiAkita.V7PhysicalReceipt
import CryptixProofs.CertiAkita.V7IndexWidth

/-!
# Physical address charges at the dynamic aggregation shape

The zero-extra specialization prices all bounded Merkle keys, every
squeeze input, the entire first extension, and all APQ2 inputs. The
rest of the transcript can use a larger message cap. Nothing here
asserts that every later absorption fits the zero-extra case.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined
open OuterAir
open Meter (Cost Word)
open Meter.Compile.APQ2 (Processor)

variable (sys : System5) (extra : ℕ)

theorem first_inside (H : Table) (nc : sys.circuits.size = 62)
    {a : Sponge.Attempt} {vk : Digest64} {claims : Array (Array Goldilocks)}
    (ok : Profile.Receipt sys Index.dynamicBounds vk claims a) :
    ∀ k y, (k,y) ∈ OracleReplay.trace (transcriptPart H)
      (Physical.firstProgram (Profile.capped sys) vk a) →
      (label (.inr (.inr k))).2.size ≤ span sys extra :=
  Physical.dynamic_fits (transcriptPart H) nc ok (le_trans (by decide) (enough _ _))

theorem first_independent (nc : sys.circuits.size = 62)
    {a : Sponge.Attempt} {vk : Digest64} {claims : Array (Array Goldilocks)}
    (ok : Profile.Receipt sys Index.dynamicBounds vk claims a)
    (H : Box (span sys extra) → Reply) (outside other : Table) :
    let program := Physical.firstProgram (Profile.capped sys) vk a
    program.run (transcriptPart (extend outside H)) =
      program.run (transcriptPart (extend other H)) := by
  let F := transcriptPart (extend outside H)
  let G := transcriptPart (extend other H)
  have replay : ∀ c : Physical.Comp (GoldilocksExt5 × Physical.State),
      (∀ k y, (k,y) ∈ OracleReplay.trace F c → (label (.inr (.inr k))).2.size ≤ span sys extra) →
      c.run F = c.run G := by
    intro c
    induction c with
    | pure => intro; rfl
    | queryBind q k ih =>
      intro good
      have fit := good q (F q) (List.mem_cons_self ..)
      have same : G q = F q := by
        unfold G F transcriptPart extend
        rw [dite_eq_left fit,dite_eq_left fit]
      rw [Cryptix.CertiFRI.Oracle.OracleComp.run_queryBind,Cryptix.CertiFRI.Oracle.OracleComp.run_queryBind,same]
      exact ih _ (fun v y h => good v y (List.mem_cons_of_mem _ h))
  exact replay _ (first_inside sys extra (extend outside H) nc ok)

variable (nc : sys.circuits.size = 62) (nw : maxWidthBound sys 5 = 1264)
    (arity : sys.fri.maxLogArity ≤ 4)

include nc nw arity

theorem dynamic_span : span sys extra = max 3134721 extra := by
  have h : Sponge.rows (Profile.capped sys) = 78368 :=
    Index.dynamic_rows (Profile.capped sys) nc nw arity
  rw [span,limit,Index.rowCap,h]
  omega

theorem dynamic_width : width sys 0 = 25078302 := by
  rw [width,dynamic_span sys 0 nc nw arity]
  decide +kernel

theorem dynamic_cost (B : Processor) (A : Strategy sys 0) :
    Port.cost B A =
      ⟨A.tape.length + B.code.length + 2*B.width + 7728909692,
       2*B.width + 2600045137,A.calls + 100⟩ := by
  have priced := dynamic_width sys nc nw arity
  unfold Port.cost
  apply congrArg₂ (fun t w => Cost.mk t w (A.calls+100)) <;> omega

end Cryptix.CertiAkita.V7.WireHash
