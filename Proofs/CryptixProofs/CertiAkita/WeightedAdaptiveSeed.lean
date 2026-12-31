import CryptixProofs.CertiAkita.WeightedRecorderLink
import CryptixProofs.CertiAkita.WeightedRecorderLinkStable

/-!
# Recovering the M22 point and targets from the transcript seed

The initial state refers to absorption zero of the tagged seed digest.
The preimage contains the pinned header, 22 point coordinates and 20
column targets. The sparse weights are absent from that preimage, so
their assignment remains an external policy. The inverse below is used
in the proof model only. The executable verifier and wire are unchanged.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

abbrev Policy := Array EF → Array EF → Array EF
abbrev Public := Array EF × Array EF

private theorem length (xs : List EF) (b : ByteArray) :
    (xs.foldl GoldilocksExt5.pushBytes b).size = b.size + 40 * xs.length := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,goldilocksExt5_pushBytes_size,List.length_cons]
    omega

private theorem strip {xs ys : List EF} {a b : ByteArray} (len : xs.length = ys.length)
    (eq : xs.foldl GoldilocksExt5.pushBytes a = ys.foldl GoldilocksExt5.pushBytes b) :
    a = b ∧ xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨eq,rfl⟩
    | cons => simp at len
  | append_singleton xs x ih =>
    induction ys using List.reverseRecOn with
    | nil => simp at len
    | append_singleton ys y _ =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at eq
      obtain ⟨prev,tail⟩ := goldilocksExt5_pushBytes_injective_both eq
      obtain ⟨head,mid⟩ := ih (ys := ys) (by simpa using len) prev
      exact ⟨head,by rw [mid,tail]⟩

theorem seed_size {point targets : Array EF} (hp : point.size = 22) (ht : targets.size = 20) :
    (whirSeedPreimage cert.params point targets).size = 1804 := by
  have header : cert.params.encodeSeedHeader.size = 124 := by decide +kernel
  unfold whirSeedPreimage
  rw [← Array.foldl_toList, ← Array.foldl_toList, length, length,
    Array.length_toList, Array.length_toList, hp,ht,header]

/-- Fixed field widths and the checked array lengths make the split
unique. There is no assumption about injectivity of a hash. -/
theorem seed_injective {p t q u : Array EF} (hp : p.size = q.size) (ht : t.size = u.size)
    (h : whirSeedPreimage cert.params p t = whirSeedPreimage cert.params q u) :
    p = q ∧ t = u := by
  simp only [whirSeedPreimage, ← Array.foldl_toList] at h
  obtain ⟨e,targets⟩ := strip (xs := t.toList) (ys := u.toList) (by simpa using ht) h
  obtain ⟨_,point⟩ := strip (xs := p.toList) (ys := q.toList) (by simpa using hp) e
  exact ⟨Array.toList_inj.mp point,Array.toList_inj.mp targets⟩

def Encoded (b : ByteArray) (a : Public) : Prop :=
  a.1.size = 22 ∧ a.2.size = 20 ∧ whirSeedPreimage cert.params a.1 a.2 = b

open Classical in
def decode (b : ByteArray) : Option Public :=
  if h : ∃ a, Encoded b a then some h.choose else none

theorem decode_iff (b : ByteArray) (a : Public) :
    decode b = some a ↔ Encoded b a := by
  unfold decode
  split
  · next ex =>
    constructor
    · intro eq
      exact Option.some.inj eq ▸ ex.choose_spec
    · intro h
      obtain ⟨p,t,eq⟩ := ex.choose_spec
      have same := seed_injective (p.trans h.1.symm) (t.trans h.2.1.symm)
        (eq.trans h.2.2.symm)
      exact congrArg some (Prod.ext same.1 same.2)
  · next no =>
    exact iff_of_false (by simp) (fun h => no ⟨a,h⟩)

def tagged : WhirQromX → Option Public
  | .hash dom bytes => if dom == .whirTranscriptInit then decode bytes.toByteArray else none
  | .compress .. => none

def lookup (D : Table) (s : Digest64) : Option Public :=
  (dbAbsorbInfo D s).bind fun info =>
    if info.1 == 0 && info.2.1 == V7Challenger.zeroDigest then
      (decodeDigest64 info.2.2.1).bind fun d => (dbPreimage D d).bind tagged
    else none

def scope (policy : Policy) (D : Table) : Scope := fun s =>
  let a := (lookup D s).getD (#[],#[])
  ⟨a.1,a.2,policy a.1 a.2⟩

attribute [local irreducible] dbAbsorbInfo dbPreimage decodeDigest64

theorem stable_lookup (D : Table) (x : WhirQromX) (u : WhirQromY) (s : Digest64)
    (nc : ¬DbHasCollision whirObs D) (absent : D x = none) (fresh : u 0 ∉ touched D)
    (ne : u 0 ≠ s) :
    lookup (Function.update D x (some u)) s = lookup D s := by
  unfold lookup
  rw [dbAbsorbInfo_update_of_ne nc absent ne]
  cases h : dbAbsorbInfo D s with
  | none => rw [Option.bind_none,Option.bind_none]
  | some info =>
    rw [Option.bind_some,Option.bind_some]
    by_cases valid : (info.1 == 0 && info.2.1 == V7Challenger.zeroDigest) = true
    · rw [ite_eq_left valid,ite_eq_left valid]
      cases read : decodeDigest64 info.2.2.1 with
      | none => rw [Option.bind_none,Option.bind_none]
      | some d =>
        have hd : u 0 ≠ d := fun eq =>
          fresh_old fresh (mem_dbTouched_of_mentioned (eq ▸ (dbAbsorbInfo_mem_mentioned h).2.1 d read))
        rw [Option.bind_some,Option.bind_some,dbPreimage_update_of_ne nc absent hd]
    · rw [ite_eq_right valid,ite_eq_right valid]

theorem stable_scope (policy : Policy) (D : Table) (x : WhirQromX) (u : WhirQromY)
    (s : Digest64) (nc : ¬DbHasCollision whirObs D) (absent : D x = none)
    (fresh : u 0 ∉ touched D) (ne : u 0 ≠ s) :
    scope policy (Function.update D x (some u)) s = scope policy D s := by
  unfold scope
  rw [stable_lookup D x u s nc absent fresh ne]

end Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive
