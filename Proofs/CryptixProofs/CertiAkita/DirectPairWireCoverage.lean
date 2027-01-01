import CryptixProofs.CertiAkita.DirectPairWireLists
import CryptixProofs.CertiAkita.DirectPairReportCandidate

/-!
# Coverage of the actual paired comparison lists

Every public job has a wire encoding at every output index, including
a rejected decode and an out-of-range choice. Message lengths follow
from parsing the observed headers. Neither agreement of the two
observations nor a successful comparison is required.
-/

namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F)
open Meter (Word)
open QuadSuccessor (Columns)

open TraceLine (Hash)
open LinkDigest (blake)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiAkita.Direct.Sequential (Packet)
open Reduction (Header)

namespace Wire

private theorem source_len {f : Front} {b : Packet} {h : Header}
    (ok : head? f b = some h) : h.q.point.length = h.x.profile.nv := by
  rw [read_head f b blake] at ok
  let inst := tape blake
  obtain ⟨_,_,_,valid⟩ := Fold.initial_request (front:=f) (H:=blake) (b:=b) (h:=h) ok
  exact valid.2.2

private theorem child_len {f : Front} {H : Hash} {b : Packet} {h : Second.Header}
    (ok : Sequential.middle (frozen f H) b H = some h) :
    h.previous.point.length = Reduction.axes h.a := by
  obtain ⟨_,_,head⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp head
  obtain ⟨len,ha,hp,_⟩ := Second.header_exact parsed
  rw [hp,ha]
  exact len

theorem covered_compare (x : Input) (s : Array F) (f : Front) (a b : Observation)
    (j : Job) (H : Hash) (room : x.context.size ≤ 2^20) :
    Covered (outputs x s ((compare f a b j).run H)) := by
  rcases j with e|e
  · rw [compare,OracleComp.run_pure,outputs]
    exact digits _ _ _ _
  cases e with
  | first =>
    rw [compare,OracleComp.run_pure,source?]
    cases ha : head? f a.packet with
    | none => exact empty
    | some h =>
      cases hb : head? f b.packet with
      | none => exact empty
      | some k => exact initial x s h k _ _ _ _ room (source_len ha) (source_len hb)
  | second =>
    rw [compare,child_run]
    cases ha : Sequential.middle (frozen f H) a.packet H with
    | none => exact empty
    | some h =>
      cases hb : Sequential.middle (frozen f H) b.packet H with
      | none => exact empty
      | some k => exact child x s h k _ _ _ _ (child_len ha) (child_len hb)

theorem Covered.index {xs : List Output} (ok : Covered xs) (i : ℕ) :
    ∃ w, witnessFormat.code xs[i]? = some w := by
  cases hit : xs[i]? with
  | none => exact ⟨_,witness_none⟩
  | some out => exact (witness_representable _).mpr (ok out (List.mem_of_getElem? hit))

end Wire

theorem witness_outputs (x : Input) (s : Array F) (f : Front) (a b : Observation)
    (j : Job) (H : Hash) (allowed : x.allowed) (out : Output)
    (mem : out ∈ outputs x s ((compare f a b j).run H)) :
    ∃ w, witnessFormat.code (some out) = some w :=
  (witness_representable _).mpr
    (Wire.covered_compare x s f a b j H allowed.2.2.2.2.2 out mem)

theorem witness_index (x : Input) (s : Array F) (f : Front) (a b : Observation)
    (j : Job) (H : Hash) (allowed : x.allowed) (i : ℕ) :
    ∃ w, witnessFormat.code (outputs x s ((compare f a b j).run H))[i]? = some w :=
  (Wire.covered_compare x s f a b j H allowed.2.2.2.2.2).index i

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
