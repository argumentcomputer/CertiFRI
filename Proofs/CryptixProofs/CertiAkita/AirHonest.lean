import Cryptix.CertiAkita.AirGenerate
import CryptixProofs.CertiAkita.AirMle

/-!
# The generated AIR request evaluates the supplied packed table

Generation supplies the 32 actual row evaluations before the final
column draw. Replaying the emitted bytes therefore gives exactly the
evaluation requested of the opening backend. This argument assumes
neither success of that backend nor success of the outer self-check.
-/

namespace Cryptix.CertiAkita.OuterAir.Prover

open Fp128 OuterGkr

variable {n tries : ℕ} {ctx : Context} {cm : Commitment} {t : Trace}
  {proof : ByteArray} {req : Request}

theorem generate_value (gen : generate? n tries ctx cm t = some (proof,req)) :
    req.value = eval req.point (packed n t) := by
  obtain ⟨_,p,z,r,_,hz,targets,point,value⟩ := generate_trace gen
  have eq := packed_eval z (powers 5 r) t
  rw [hz] at eq
  rw [value, point, eq]
  apply eval_congr
  intro j hj
  rw [powers_length] at hj
  simp [Packet.val, target_eq, targets, List.getElem?_range (show j < 32 from hj)]

/-- The raw generator returns canonical bytes whose replay determines
the correct point length and packed scalar. -/
theorem generate_checked (gen : generate? n tries ctx cm t = some (proof,req)) :
    request? n ctx cm proof = some req ∧ req.point.length = n+5 ∧
    req.value = eval req.point (packed n t) :=
  ⟨generate_replay gen, generate_length gen, generate_value gen⟩

/-- Verification on a successfully generated frame calls the supplied
backend on the original commitment and the exact generated request. -/
theorem generate_verify (gen : generate? n tries ctx cm t = some (proof,req))
    (opening : ByteArray) (check : Check) :
    OuterAir.verify n ctx cm proof opening check = check cm req opening := by
  change (request? n ctx cm proof).any (fun x => check cm x opening) = _
  rw [generate_replay gen]
  rfl

/-- The extra outer verification in the wrapper cannot change the
result, including when a bounded nonce search exhausts its budget. -/
theorem self_check_eq (n tries : ℕ) (ctx : Context) (cm : Commitment) (t : Trace) :
    OuterAir.prove? n tries ctx cm t = generate? n tries ctx cm t := by
  unfold OuterAir.prove?
  cases gen : generate? n tries ctx cm t with
  | none => rfl
  | some p =>
    obtain ⟨b, r⟩ := p
    obtain ⟨run,len,val⟩ := generate_checked gen
    simp only [bind, Option.bind_some, run, len, val, and_self, ↓reduceIte, pure]

end Cryptix.CertiAkita.OuterAir.Prover
