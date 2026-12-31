import CryptixProofs.CertiAkita.BlindedLeafCoupling
import CryptixProofs.CertiAkita.BlindedMerkle

/-!
# The exposed tree under the WHIR byte encoding

The view uses the unindexed leaf game. The oracle for this game is a
projection of the full WHIR oracle, sharing the verifier's leaf and
internal-node domains. All layers are exposed, even the unopened
leaf digests.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Leaf

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.WhirZk
open scoped Classical

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Zk
  Merkle

variable {L : ℕ} (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Payload)
  (known : Shown opened → Payload) (salts : Salts opened)

abbrev Exposure := SaltedMerkleView L Payload Salt64 Digest64 opened
abbrev Request := UnindexedSaltedQuery Payload Salt64 Digest64

def address : Request → WhirQromX
  | .leaf p σ => key p σ
  | .compress a b => node a b

def answer (H : Oracle) (x : Request) := H (address x) 0

theorem answer_leaf (H : Oracle) (p : Payload) (σ : Salt64) :
    answer H (.leaf p σ) = (active H).hashRows #[p.val ++ encode σ] :=
  (hash_leaf H p σ).symm

theorem answer_node (H : Oracle) (a b : Digest64) :
    answer H (.compress a b) = (active H).compress a b :=
  (compress H a b).symm

def hidden (i : Hidden opened) : Payload := rows (unopenedEquiv opened i).val

def disclosed (j : Fin opened.card) : Request :=
  .leaf (known (openedEquiv opened j)) (salts j)

def tree (H : Oracle) (d : Hidden opened → Digest64) : Exposure opened :=
  let shown := (queryFin (disclosed opened known salts)).run (answer H)
  let leaves := List.ofFn (combineLeafDigests opened shown d)
  ⟨known,fun i => salts ((openedEquiv opened).symm i),
    (buildUnindexedMerkleLayers depth leaves).run (answer H)⟩

def record (H : Oracle) (d : Hidden opened → WhirQromY) : Exposure opened :=
  tree depth opened known salts H (fun i => d i 0)

/-- The opened payload and salt are serialized together in each
revealed leaf. The salt codec is a bijection. -/
def bytes (view : Exposure opened) (i : Shown opened) :=
  (view.openedRows i).val ++ encode (view.openedSalts i)

/-- Run the original real computation against the restriction of the
same WHIR oracle. The equality holds for every continuation. -/
theorem real_run (σ : Hidden opened → Salt64)
    (D : Exposure opened → OracleComp (UnindexedSaltedAns Payload Salt64 Digest64) Bool)
    (H : Oracle) :
    (realUnindexedMerkleComp depth rows opened salts σ D).run (answer H) =
      (D (record depth opened (fun i => rows i.val) salts H
        (fun i => H (key (hidden opened rows i) (σ i))))).run (answer H) := by
  unfold realUnindexedMerkleComp record tree
  simp only [run_bind,queryFin_run]
  rfl

theorem invariant :
    Off (hidden opened rows) salts (record depth opened known salts) := by
  intro σ fresh G H d same
  let S := Finset.univ.image fun i =>
    (UnindexedSaltedQuery.leaf (hidden opened rows i) (σ i) : Request)
  have skip (a b : Digest64) : UnindexedSaltedQuery.compress a b ∉ S := by simp [S]
  have away (x : Request) (hx : x ∉ S) : answer G x = answer H x := by
    unfold answer
    apply congrFun
    apply same
    intro i eq
    cases x with
    | compress => contradiction
    | leaf p τ =>
      obtain ⟨rfl,rfl⟩ := key_injective eq
      exact hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have shown : (queryFin (disclosed opened known salts)).run (answer G) =
      (queryFin (disclosed opened known salts)).run (answer H) := by
    rw [queryFin_run,queryFin_run]
    exact funext fun j => congrFun (same _ fun i =>
      visible_key _ _ _ _ fresh i j) 0
  unfold record tree
  rw [shown]
  dsimp only
  rw [no_query_run (noQueryIn_buildUnindexedMerkleLayers S skip _ _) away]

end Cryptix.CertiAkita.BlindedHop.Leaf
