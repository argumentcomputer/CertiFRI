import CryptixProofs.CertiAkita.V7RowLocalHistory
import CryptixProofs.CertiAkita.V7LiveBound
import CryptixProofs.CertiAkita.V7RowLink
import CryptixProofs.CertiAkita.V7RecordSum

/-!
# Instantiations of the mutable database bounds on physical opening tests

Each test is parameterized by the rows in the current Merkle database.
Changing the database preserves its answer whenever the two row
functions coincide on the roots read from the stored parent inputs.
These are local transition bounds, before any change of oracle basis.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.LiveRows

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiAkita.Qrom
open Oracle (FractionLE Balanced)
open RowLog (Log Query Collision Distinct)
open Chain (Row)
open scoped Classical

set_option exponentiation.threshold 1024

open Recovery
open PrefixChain (Parent Side)
open DrawPins (Rows)
open WireHash (Table)
open scoped Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

def interpretation (c : Rows) : PrefixPrice.Interpret := fun _ _ => c

private theorem local_mark {M Y : Type} {k : ℕ}
    (refs : M → List Digest64) (ok : Y → Prop) (log : Y → List M)
    (test : Y → Rows → Row k → Prop)
    (eq : ∀ u, ok u → ∀ c d, RowLocal.Agree c d ((log u).flatMap refs) → test u c = test u d) :
    Local refs (fun c ms z => ∃ u, (ok u ∧ log u = ms) ∧ test u c z) := by
  intro c d ms same
  funext z
  apply propext
  apply exists_congr
  intro u
  apply and_congr_right
  intro h
  rw [eq u h.1 c d (h.2.symm ▸ same)]

variable (sys : System5) (extra : ℕ) (b : Stark.BatchBounds)
    (vk : Digest64) (outside : Table)

def tensor (G : Wide.Side sys extra) (c : Rows) :=
  (tensorProgram sys extra b vk outside (interpretation c)).mark G

def fold (i : Fin 33) (G : Side sys extra (target i)) (c : Rows) :=
  (foldProgram sys extra b vk outside (interpretation c) i).mark G

def terminal (i : Fin 33) (G : Side sys extra (target i)) (c : Rows) :=
  (queryProgram sys extra b vk outside (interpretation c) i).mark G

theorem tensor_cert (G : Wide.Side sys extra) :
    Certified (tensor sys extra b vk outside G) (RowLink.refs sys extra vk)
      (RecoverPrice.tensorRate (Profile.schedule sys)) := by
  refine ⟨RowLink.refs_length sys extra vk,?_,RecoverPrice.tensor_nonneg _,
    fun c ms => tensor_rare sys extra b vk outside (interpretation c) G ms⟩
  intro c d ms same
  funext z
  apply propext
  apply exists_congr
  intro u
  apply and_congr_right
  intro h
  have commute := RowLocal.tensor_log (u := u) (v := u) (p := interpretation c)
    (q := interpretation d) rfl (fun r hr => same r (h ▸ RowLink.tensor u hr))
  rw [commute]

theorem fold_cert (i : Fin 33) (G : Side sys extra (target i)) :
    Certified (fold sys extra b vk outside i G) (RowLink.refs sys extra vk)
      (RecoverPrice.foldRate (Profile.schedule sys)) := by
  refine ⟨RowLink.refs_length sys extra vk,?_,RecoverPrice.fold_nonneg _,
    fun c ms => fold_rare sys extra b vk outside (interpretation c) i G ms⟩
  refine local_mark _ (fun u : Witness sys extra b vk outside i G => i.val < u.f.arities.length)
    (fun u => u.foldLog) (fun u c => u.foldTest (interpretation c)) ?_
  intro u small c d same
  exact RowLocal.fold_log (u := u) (v := u) (p := interpretation c)
    (q := interpretation d) small rfl (fun r hr => same r (RowLink.fold u hr))

theorem terminal_cert (count : sys.fri.numQueries = 187) (i : Fin 33)
    (G : Side sys extra (target i)) :
    Certified (terminal sys extra b vk outside i G) (RowLink.refs sys extra vk)
      Schedule.terminalRate := by
  refine ⟨RowLink.refs_length sys extra vk,?_,by unfold Schedule.terminalRate;positivity,
    fun c ms => query_rare sys extra b vk outside (interpretation c) count i G ms⟩
  refine local_mark _ (fun u : Witness sys extra b vk outside i G => u.AtEnd)
    (fun u => u.log) (fun u c => u.finalTest (interpretation c)) ?_
  intro u depth c d same
  exact RowLocal.terminal_log (u := u) (v := u) (p := interpretation c)
    (q := interpretation d) count.le depth depth rfl (fun r hr => same r (RowLink.terminal u hr))

end Cryptix.CertiAkita.V7.LiveRows
