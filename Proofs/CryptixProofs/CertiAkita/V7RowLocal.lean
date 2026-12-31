import CryptixProofs.CertiAkita.V7RowLocalHistory
import CryptixProofs.CertiAkita.V7RowLocalPart

/-!
# Finite root lists for the sampled opening

There are at most four input roots and at most 32 FRI roots.
A table restricted to these addresses is sufficient for the exact
charged event. Root counts do not bound the number of stored rows.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLocal

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open PcsRbr (TensorChal)
open DrawPins (Rows Header Shard)
open scoped Classical

def restrict (c : Rows) (rs : List Digest64) : Rows :=
  fun r => if r ∈ rs then c r else fun _ _ _ => none

theorem agree_restrict (c : Rows) (rs : List Digest64) : Agree c (restrict c rs) rs := by
  intro r mem
  rw [restrict,ite_eq_left mem]

theorem outside {c : Rows} {rs : List Digest64} {r : Digest64} (off : r ∉ rs) :
    restrict c rs r = fun _ _ _ => none := by
  rw [restrict,ite_eq_right off]

theorem history_length (sys : System5) (hdr : Header) (π : Shard) (n : ℕ) :
    (history sys hdr π n).length ≤ 4+n := by
  have le := List.length_take_le n π.openingProof.commitPhaseCommits.toList
  unfold history
  rw [List.length_append,List.length_append]
  have aux : sys.preprocessedCommit.toList.length ≤ 1 := by
    cases sys.preprocessedCommit <;> simp
  exact Nat.add_le_add (show 3 + sys.preprocessedCommit.toList.length ≤ 4 by omega) le

variable {sys : System5} {vk : Digest64} {a : V7.Sponge.Attempt} {H : WireHash.Table}
    {hdr : Header} {π : Shard}

theorem sampled (fixed : sys.FixedOk) (yes : WireHash.execute sys vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π)
    (c : Rows) (θ : ℝ) (s : PcsPart.Site) :
    let f := frame sys vk a H 0 π
    let rs := history sys hdr π f.arities.length
    rs.length ≤ 36 ∧ PcsPart.located f c θ s = PcsPart.located f (restrict c rs) θ s := by
  intro f rs
  have ok : f.Shape := (f.passed (PcsStep.passed yes hh hp)).1
  have rounds : f.arities.length ≤ 32 := (RecoverLayout.sizes fixed yes hh hp).rounds
  refine ⟨(history_length sys hdr π f.arities.length).trans (by omega),?_⟩
  apply located ok
  change Agree c (restrict c rs) (roots (f.actual ok) f.arities.length)
  rw [recorded fixed yes hh hp ok le_rfl]
  exact agree_restrict c rs

end Cryptix.CertiAkita.V7.RowLocal
