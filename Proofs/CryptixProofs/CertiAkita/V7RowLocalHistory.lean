import CryptixProofs.CertiAkita.V7RowLocalFrame
import CryptixProofs.CertiAkita.V7RecordFold
import CryptixProofs.CertiAkita.V7RecordTensor

/-!
# Changing row interpretations across matching recorded executions

Each comparison allows two different interpretations. Their values
need only agree on the roots recorded by the tested round. The
conclusions compare the entire predicates on candidate rows.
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

open Recovery
open PrefixPrice (Interpret)

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
    {p q : Interpret}

theorem tensor_log {G : Wide.Side sys extra} {u v : Wide.Witness sys extra b vk outside G}
    (log : u.log = v.log)
    (same : Agree (u.com p) (v.com q) (history (Profile.capped sys) u.hdr u.π 0)) :
    u.check p = v.check q := by
  have exactRoots := recorded (FixedKey.facts _ _ u.conditions.fixed).fixed u.yes
    u.hh u.hp u.shape (Nat.zero_le _)
  rw [←exactRoots] at same
  obtain ⟨sh,raw,_⟩ := u.unique v q log
  refine (tensor (Profile.schedule sys) u.shape same).trans ?_
  exact TensorProjection.test_eq _ u.shape v.shape rfl sh raw rfl

variable {k : Fin 33} {G : PrefixChain.Side sys extra (target k)}
    {u v : Witness sys extra b vk outside k G}

theorem fold_log (hi : k.val < u.f.arities.length) (log : u.foldLog = v.foldLog)
    (same : Agree (u.com p) (v.com q) (history (Profile.capped sys) u.hdr u.π (k.val+1))) :
    u.foldTest p = v.foldTest q := by
  have exactRoots := recorded (FixedKey.facts _ _ u.fixed).fixed u.yes
    u.load.head u.load.proof u.shape (Nat.succ_le_of_lt hi)
  rw [←exactRoots] at same
  have left := fold (Profile.schedule sys) (u := u.f.actual u.shape) (i := k.val) same
  have right := u.fold_event v (fun _ _ => v.com q) hi log
  have result : FoldLaw.event (Profile.schedule sys) (u.f.actual u.shape) (u.com p) k.val =
      FoldLaw.event (Profile.schedule sys) (v.f.actual v.shape) (v.com q) k.val :=
    left.trans right
  unfold Witness.foldTest
  rw [result]

theorem terminal_log (count : sys.fri.numQueries ≤ 187) (eu : u.AtEnd) (ev : v.AtEnd)
    (log : u.log = v.log)
    (same : Agree (u.com p) (v.com q) (history (Profile.capped sys) u.hdr u.π k.val)) :
    u.finalTest p = v.finalTest q := by
  have exactRoots := recorded (FixedKey.facts _ _ u.fixed).fixed u.yes
    u.load.head u.load.proof u.shape (u.length eu).symm.le
  rw [←exactRoots,←u.length eu] at same
  have left := terminal_view (f := u.f) u.shape count same (Profile.schedule sys).physicalTheta
  have eq := (u.same v log).view_eq eu ev
  unfold Witness.finalTest
  rw [left,eq]

end Cryptix.CertiAkita.V7.RowLocal
