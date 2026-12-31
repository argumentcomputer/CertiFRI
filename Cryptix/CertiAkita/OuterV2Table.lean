import Cryptix.CertiAkita.OuterV2
import Cryptix.CertiAkita.OuterGkrProver

/-!
# Indexed GKR with a full public table

The caller supplies all groups in leaf order. Replay determines the
evaluation point, then the verifier evaluates both LogUp columns of
that table directly. This path requires no commitment-opening oracle.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

/-- Every successful descent prepends exactly the fan's number of bits. -/
theorem descend_length {H : Oracle} {l : Layer} {link : Digest64} {v : Ext}
    {c : Children} {low high : Nonce} {out : State}
    (h : descendWith H l link v c low high = some out) :
    out.point.length = l.n + c.fan.bits := by
  unfold descendWith at h
  obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases c with
  | two a b =>
    cases h
    rw [List.length_cons, l.size]
    rfl
  | four a b c d =>
    obtain ⟨y,_,done⟩ := Option.bind_eq_some_iff.mp h
    cases done
    rw [List.length_cons, List.length_cons, l.size]
    rfl

theorem Layer.finish_length {l : Layer} {H : Oracle} {p : Packet l.fan}
    {lam : Ext} {result : OuterRound.Result} {out : State}
    (h : l.finish H p lam result = some out) :
    out.point.length = l.n + l.fan.bits := by
  unfold finish at h
  split at h
  · have len := descend_length h
    rw [p.shape] at len
    exact len
  · cases h

theorem Layer.run_length {l : Layer} {H : Oracle} {link : Digest64} {v : Node}
    {p : Packet l.fan} {out : State} (h : l.run H link v p = some out) :
    out.point.length = l.n + l.fan.bits := by
  unfold run at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  exact finish_length ok

theorem layer_length {H : Oracle} {anchor : Digest64} {fan : Fan} {n remain : Nat}
    {s out : State} {b : ByteArray}
    (h : layerWith H anchor fan n remain s b = some out) :
    out.point.length = n + fan.bits := by
  unfold layerWith at h
  split at h
  · obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp h
    exact Layer.run_length run
  · cases h

theorem walk_length {H : Oracle} {anchor : Digest64} {s out : State} {b : ByteArray}
    {bits remain : Nat} (start : s.point = [])
    (h : walkWith H anchor s b bits remain = some out) :
    out.point.length = bits := by
  cases bits with
  | zero =>
    cases h
    rw [start]
    rfl
  | succ n =>
    cases n with
    | zero => exact layer_length h
    | succ d =>
      rw [walkWith] at h
      obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp h
      exact layer_length last

theorem replay_length {H : Oracle} {ctx : Context} {bits : Nat} {proof : ByteArray}
    {out : State} (h : replayWith H ctx bits proof = some out) :
    out.point.length = bits := by
  obtain ⟨s,hs,hw⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,_,_,_,_,rfl⟩ := (initial_iff ..).mp hs
  exact walk_length rfl hw

def checkLeaf (ctx : Context) (groups : Array (List Entry)) (s : State) : Bool :=
  decide (s.node = evaluate s.point (lookup (groups.map (group ctx.alpha ctx.beta))))

/-- Check the trusted depth bound before computing the power of two.
Both missing and excess groups reject, even when they are empty. -/
def verifyTableWith (H : Oracle) (ctx : Context) (bits : Nat)
    (groups : Array (List Entry)) (proof : ByteArray) : Bool :=
  if bits ≤ 257 then
    if groups.size = 2^bits then verifyWith H ctx bits proof (checkLeaf ctx groups)
    else false
  else false

def verifyTable := verifyTableWith Key.blake

theorem verifyTable_iff (H : Oracle) (ctx : Context) (bits : Nat)
    (groups : Array (List Entry)) (proof : ByteArray) :
    verifyTableWith H ctx bits groups proof = true ↔
      bits ≤ 257 ∧ groups.size = 2^bits ∧
        ∃ out, replayWith H ctx bits proof = some out ∧
          out.node = evaluate out.point (lookup (groups.map (group ctx.alpha ctx.beta))) := by
  unfold verifyTableWith
  by_cases depth : bits ≤ 257
  · by_cases size : groups.size = 2^bits
    · simp only [depth, size, ↓reduceIte, true_and, verify_iff, checkLeaf, decide_eq_true_eq]
    · simp [size]
  · simp [depth]

/-- The fallback in `lookup` cannot supply an evaluation cell on an
accepted frame. The input size equals the entire final Boolean domain. -/
theorem verified_domain {H : Oracle} {ctx : Context} {bits : Nat}
    {groups : Array (List Entry)} {proof : ByteArray} {out : State}
    (accepted : verifyTableWith H ctx bits groups proof = true)
    (run : replayWith H ctx bits proof = some out) :
    (groups.map (group ctx.alpha ctx.beta)).size = 2^out.point.length := by
  rw [Array.size_map, ((verifyTable_iff ..).mp accepted).2.1, replay_length run]

end Cryptix.CertiAkita.OuterGkr.V2
