import Cryptix.CertiAkita.OuterV2Incremental
import CryptixProofs.CertiAkita.OuterV2Cache

/-!
# Invariant of the incrementally folded table

The entire child tuple on the stored table agrees with evaluating the
original table at the past challenges followed by any suffix. This
includes every interpolation sample and the empty suffix.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Cache

open Fp128 OuterLogUp

structure Valid (fan : Fan) (n : Nat) (original table : Array Node) (past : List Ext) : Prop where
  size : table.size = 2^(n+fan.bits)
  columns : ∀ xs : List Ext,
    atChildren fan xs (lookup table) = atChildren fan (past ++ xs) (lookup original)

theorem initial (fan : Fan) (n : Nat) (t : Array Node) (size : t.size = 2^(n+fan.bits)) :
    Valid fan n t t [] := ⟨size,fun _ => rfl⟩

theorem advance {fan : Fan} {n : Nat} {original table : Array Node} {past : List Ext}
    (ok : Valid fan (n+1) original table past) (r : Ext) :
    Valid fan n original (shrink fan table r) (past ++ [r]) := by
  refine ⟨shrink_size_pow fan table r ok.size, ?_⟩
  intro xs
  rw [shrink_eval fan table r xs ok.size, ok.columns, List.append_assoc]
  rfl

private theorem cube_prepend (f : List Ext → Ext) (past xs : List Ext) (n : Nat) :
    OuterRound.cube (fun u => f (past ++ u)) n xs = OuterRound.cube f n (past ++ xs) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp only [OuterRound.cube, ih, List.append_assoc]

theorem message_eq (l : Layer) (lam : Ext) {n : Nat} {original table : Array Node}
    {past : List Ext} (ok : Valid l.fan n original table past) (v : Ext) :
    message l lam table past = fastMessage l.fan l.n l.point lam (lookup original) past v := by
  let f := summand l.fan l.point lam (lookup original)
  have e : (fun u => equality l.point (past ++ u) *
      (fastChildren l.fan u (lookup table)).gate lam) = fun u => f (past ++ u) := by
    funext u
    rw [fastChildren_eq, ok.columns]
    rfl
  rw [message, fastMessage_eq, OuterRound.denseMessage]
  simp only [e, cube_prepend]
  rfl

end Cryptix.CertiAkita.OuterGkr.V2.Cache
