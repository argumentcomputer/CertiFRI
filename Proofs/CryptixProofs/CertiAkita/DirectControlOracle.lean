import CryptixProofs.CertiAkita.DirectControlOracleQuery
import CryptixProofs.CertiAkita.DirectControlSerialLaw
import CryptixProofs.CertiAkita.DirectForkAdmissionTape

/-!
# Compiling bounded ordinary oracle programs to metered circuits

A query selects the continuation using the measured answer word.
The serial construction retains this word coherently. A finished
branch instead asks at emptyKey and ignores the answer until the
fixed budget is exhausted. Both inputs and interpreted outputs may
be arbitrary types. Only the physical registers need to be finite.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState permUnitary stdOraclePerm permUnitary_comp)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Meter (Circuit)
open Qrom (xor)
open scoped Classical

open Fork.Tail (Calls)

variable {I α β : Type}

namespace Oracle

def key : Calls α → Space
  | .pure _ => emptyKey
  | .queryBind z _ => z

def tail : Calls α → Digest64 → Calls α
  | .pure value, _ => .pure value
  | .queryBind _ k, answer => k answer

theorem tail_run (p : Calls α) (H : Hash) :
    (tail p (H (key p))).run H = p.run H := by
  cases p <;> rfl

theorem tail_bound (p : Calls α) {q : ℕ} (bound : p.QueryBound (q+1)) (d : Digest64) :
    (tail p d).QueryBound q := by
  cases p with
  | pure => trivial
  | queryBind z k => exact bound d

theorem no_calls (p : Calls α) (bound : p.QueryBound 0) (H G : Hash) :
    p.run H = p.run G := by
  cases p with
  | pure => rfl
  | queryBind z k => exact False.elim bound

end Oracle

theorem can_oracle (P : I → Calls α) {q : ℕ} (bound : ∀ i, (P i).QueryBound q) :
    Can q (fun i H f => f ((P i).run H)) := by
  induction q generalizing I with
  | zero =>
    have fixed := pure_can 0 (fun i => (P i).run (fun _ => Digest64.zero))
    exact fixed.congr fun i H f => congrArg f (Oracle.no_calls (P i) (bound i) _ H)
  | succ q ih =>
    let next := fun z : I × Digest64 => Oracle.tail (P z.1) z.2
    have continuation := ih next (fun z => Oracle.tail_bound _ (bound z.1) z.2)
    have both := (can_query (fun i => Oracle.key (P i))).thenDo continuation
    rw [Nat.add_comm 1 q] at both
    exact both.congr fun i H f => congrArg f (Oracle.tail_run (P i) H)

theorem can_oracle_map (P : I → Calls α) {q : ℕ} (bound : ∀ i, (P i).QueryBound q)
    (read : I → α → β) : Can q (fun i H f => f (read i ((P i).run H))) :=
  (can_oracle P bound).map id read

end Cryptix.CertiAkita.Direct.Control
