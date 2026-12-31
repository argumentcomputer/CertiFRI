import CryptixProofs.CertiAkita.V7RowLocalTest
import CryptixProofs.CertiAkita.V7RecoverLayoutRead
import CryptixProofs.CertiAkita.V7RecordFinal

/-!
# Commitment lists of the sampled physical opening

The abstract input roots equal the three shard roots followed by the
optional fixed root. The additional roots are an exact prefix of the
FRI commitment array. Any repetition of a root is preserved.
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

variable (f : Frame) (ok : f.Shape)

theorem input_size : f.Shape → f.roots.size = f.shape.length := by
  intro checked
  simp only [Frame.Shape,shapeOkMultiArity,Bool.and_eq_true,beq_iff_eq] at checked
  exact checked.1.1.1.1.1.1.1.1.1.2

theorem input_roots : List.ofFn ((f.actual ok).msg 0).inputRoots = f.roots.toList := by
  have len : (f.actual ok).P.batches = f.roots.size := (input_size f ok).symm
  apply List.ext_getElem (by rw [List.length_ofFn,Array.length_toList,len])
  intro i _ hi
  rw [List.getElem_ofFn]
  have hit : f.roots.toList[i]? = some f.roots.toList[i] := List.getElem?_eq_getElem hi
  change (digestsIn (messagesMulti f.params f.arities f.roots f.points f.values
    f.π.openingProof 0)).getD i default = _
  simp only [messagesMulti,ite_true,Checks.digestsIn_firstMessage,List.getD_eq_getElem?_getD,
    hit,Option.getD_some]

theorem commitment {i : ℕ} (lt : i < f.arities.length) :
    ((f.actual ok).msg (i+1)).commitRoot =
      f.π.openingProof.commitPhaseCommits.getD i default := by
  change (digestsIn (messagesMulti f.params f.arities f.roots f.points f.values
    f.π.openingProof (i+1))).getD 0 default = _
  simp [messagesMulti,lt,digestsIn]

theorem commit_roots {n : ℕ} (le : n ≤ f.arities.length) :
    (List.range n).map (fun i => ((f.actual ok).msg (i+1)).commitRoot) =
      f.π.openingProof.commitPhaseCommits.toList.take n := by
  have len := (Recovery.shape_last _ ok).2
  apply List.ext_getElem (by simp only [List.length_map,List.length_range,List.length_take,
    Array.length_toList,len,min_eq_left le])
  intro i hi hi'
  have lt : i < n := by simpa only [List.length_map,List.length_range] using hi
  have sized : i < f.π.openingProof.commitPhaseCommits.size := lt.trans_le (le.trans_eq len.symm)
  rw [List.getElem_map,List.getElem_range,commitment _ _ (lt.trans_le le),List.getElem_take,
    Array.getElem_toList,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem sized,Option.getD_some]

theorem prefix_eq {n : ℕ} (le : n ≤ f.arities.length) :
    roots (f.actual ok) n = f.roots.toList ++ f.π.openingProof.commitPhaseCommits.toList.take n := by
  rw [roots,input_roots,commit_roots _ _ le]

theorem all :
    roots (f.actual ok) (f.actual ok).P.rounds =
      f.roots.toList ++ f.π.openingProof.commitPhaseCommits.toList := by
  change roots (f.actual ok) f.arities.length = _
  rw [prefix_eq _ _ le_rfl,List.take_of_length_le]
  rw [Array.length_toList,(Recovery.shape_last f ok).2]

def history (sys : System5) (hdr : Header) (π : Shard) (n : ℕ) :=
  [hdr.stage1Commit,π.stage2Commit,π.quotientCommit] ++ sys.preprocessedCommit.toList ++
    π.openingProof.commitPhaseCommits.toList.take n

variable {sys : System5} {vk : Digest64} {a : V7.Sponge.Attempt} {H : WireHash.Table}
    {hdr : Header} {π : Shard}

theorem recorded (fixed : sys.FixedOk) (yes : WireHash.execute sys vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π)
    (shape : (frame sys vk a H 0 π).Shape) {n : ℕ}
    (le : n ≤ (frame sys vk a H 0 π).arities.length) :
    roots ((frame sys vk a H 0 π).actual shape) n = history sys hdr π n := by
  rw [prefix_eq _ _ le,(RecoverLayout.recover fixed yes hh hp).roots_eq,RecoverLayout.roots,history]
  cases sys.preprocessedCommit <;> rfl

end Cryptix.CertiAkita.V7.RowLocal
