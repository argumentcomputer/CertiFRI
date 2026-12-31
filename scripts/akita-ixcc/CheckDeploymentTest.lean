import CheckDeployment
import Ix.Cert.MultiStark.StarkKey
import Lean

/-!
# The 136-query degree boundary using Ix's own v7 key encoder

Both controls use the same single circuit equating the main and
fixed columns. The only change to the fixed trace is its encoded
height. The circuit digest is regenerated from the new description.
These keys use the sample encoder's placeholder fixed root and do
not claim production authorization or STARK acceptance.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.V7Raw.Deployment.Test

open Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark (BatchBounds)
open Cryptix.CertiFRI.P3.Wire (encU64)
open Ix.Cert.MultiStark Ix.Cert.MultiStark.V7PureVerifier

def circuit (d : Nat) : StarkKey.SysCircuit where
  mainWidth := 1
  preprocessedWidth := 1
  preprocessedHeight := 2^d
  maxConstraintDegree := 1
  lookupGroupSize := 1
  lookupPrefixLen := 2
  nodes := #[.var .main .current 0,.var .preprocessed .current 0,.sub 0 1]
  zeros := #[2]
  lookups := #[]

def encoded (d : Nat) (queries : Nat := 136) :=
  StarkKey.encodeSingleCircuitV7Vk (circuit d) 4 queries 3

def bounds : BatchBounds := ⟨1,1,0,18,2^28,0⟩

private def one (d : Nat) (queries : Nat) (accepted : Bool) :=
  (decodeV7Key (encoded d queries)).any fun k =>
    k.sys.maxLogDegree == 28 && (k.sys.circuits.getD 0 default).preprocessedHeight == 2^d &&
    FixedKey.check k.sys bounds && FixedKey.check (Profile.capped k.sys) bounds == accepted

theorem witness :
    ∃ k, decodeV7Key (encoded 27) = some k ∧
      FixedKey.check (Profile.capped k.sys) bounds = true := by
  have h : one 27 136 true = true := by decide +kernel
  obtain ⟨k,read,checks⟩ := (Option.any_eq_true ..).mp h
  exact ⟨k,read,beq_iff_eq.mp (Bool.and_eq_true_iff.mp checks).2⟩

theorem distinct :
    ∃ k, decodeV7Key (encoded 28) = some k ∧ FixedKey.check k.sys bounds = true ∧
      FixedKey.check (Profile.capped k.sys) bounds = false := by
  have h : one 28 136 false = true := by decide +kernel
  obtain ⟨k,read,checks⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp checks
  exact ⟨k,read,(Bool.and_eq_true_iff.mp prior).2,beq_iff_eq.mp last⟩

private def header (d : Nat) : ByteArray :=
  ⟨(encU64 1 ++ encU64 1 ++ [1] ++ encU64 1 ++ List.replicate 64 0 ++
    encU64 1 ++ [d.toUInt8] ++ encU64 1 ++ encU64 18 ++ List.replicate 144 0 ++ encU64 0).toArray⟩

private def controls : IO Unit := do
  for (d,q) in [(27,136),(28,136),(28,142)] do
    let vk := encoded d q
    let some k := decodeV7Key vk | throw (IO.userError "decoder rejected generated v7 key")
    unless (StarkKey.validateV7 vk).isOk && Profile.prepared k.sys bounds do
      throw (IO.userError "Ix validation or preparation failed")
    let fits := q != 136 || d == 27
    unless one d q fits && Prefix.check k.sys bounds (header d) == fits do
      throw (IO.userError s!"wrong fixed policy at log height {d} with {q} queries")
    let bad := vk.set! 6 (vk.get! 6 ^^^ 1)
    if (decodeV7Key bad).isSome then throw (IO.userError "incorrect key digest accepted")

run_cmd controls

end Ix.Cert.Akita.Binding.V7Raw.Deployment.Test
