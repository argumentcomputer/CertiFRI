import Cryptix.CertiAkita.BookWire

/-!
# The two transmitted terminal segments of a direct opening

The predecessor supplies five blocks of four `t` rings and the digest of
the omitted last block. The terminal supplies five `e` rings and its own
last-block digest. The six fold challenges and the two missing blocks
must still be derived by the algebraic verifier.

Both public schedules select a direct L2 terminal. The signed wire range
therefore comes solely from the 16-bit representation. The scheduled
independent infinity cap is absent, as required by
`TerminalFoldParams::validate_terminal_linf_cap` at revision 3bb2915.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookWire

open Fp128 (F)
open Fp128.Wire (Frame Framed Message Site)

structure Terminal where
  t : Array F
  tDigest : ByteArray
  e : Array F
  eDigest : ByteArray
  foldNonce : Nat
  workNonce : Nat
  z : Array Int

/-- One-based distance from the end of the fixed schedule. The variable
response and its length are outside the message array. -/
def fromEnd? (f : Framed) (n : Nat) : Option Message :=
  if n ≤ f.messages.size then (f.messages[f.messages.size - n]?).map Frame.message
  else none

/-- Extract the terminal fields from a parsed opening without scanning
or copying the rest of the messages. Sizes and bounds follow from parse. -/
def terminal? (f : Framed) : Option Terminal := do
  let .fields t ← fromEnd? f 157 | none
  let .digest td ← fromEnd? f 156 | none
  let .fields e ← fromEnd? f 4 | none
  let .digest ed ← fromEnd? f 3 | none
  let .nonce fold ← fromEnd? f 2 | none
  let .nonce work ← fromEnd? f 1 | none
  return ⟨t,td,e,ed,fold,work,f.coordinates⟩

structure TerminalSpec (f : Framed) (v : Terminal) : Prop where
  t : fromEnd? f 157 = some (.fields v.t) ∧ v.t.size = 5 * 4 * 64
  tDigest : fromEnd? f 156 = some (.digest v.tDigest) ∧ v.tDigest.size = 32
  e : fromEnd? f 4 = some (.fields v.e) ∧ v.e.size = 5 * 64
  eDigest : fromEnd? f 3 = some (.digest v.eDigest) ∧ v.eDigest.size = 32
  fold : fromEnd? f 2 = some (.nonce v.foldNonce) ∧ v.foldNonce < 2^12
  work : fromEnd? f 1 = some (.nonce v.workNonce) ∧ v.workNonce < 2^(3+7)
  z : v.z = f.coordinates
  rice : Rice.decode f.response = some v.z

private def suffixSites : List Site := ((levels .nv30).drop 6).flatten

private theorem suffix_eq (p : Profile) : ∃ pre, sites p = pre ++ suffixSites := by
  let i := (levels p).length - 2
  have same : (levels p).drop i = (levels .nv30).drop 6 := by cases p <;> rfl
  refine ⟨((levels p).take i).flatten, ?_⟩
  rw [sites,suffixSites,← same,← List.flatten_append,List.take_append_drop]

private def Contents (s : Site) (m : Option Message) : Prop :=
  match s with
  | .fields n => ∃ xs : Array F, m = some (.fields xs) ∧ xs.size = n
  | .digest => ∃ b : ByteArray, m = some (.digest b) ∧ b.size = 32
  | .fold => ∃ x, m = some (.nonce x) ∧ x < 2^12
  | .work bits => ∃ x, m = some (.nonce x) ∧ bits ≤ 57 ∧ x < 2^(bits+7)

private theorem contents_of_fits (s : Site) (m : Message) (h : fits s m = true) :
    Contents s (some m) := by
  cases s <;> cases m <;> simp_all [fits,Contents]

variable {p : Profile} {bs : ByteArray} {f : Framed} {v : Terminal}

private theorem suffix_read (h : parse p bs = some f) (n : Nat) (s : Site) (hn : n ≤ 160)
    (pos : suffixSites[160-n]? = some s) : Contents s (fromEnd? f n) := by
  have ok := parse_valid h
  have len : suffixSites.length = 160 := by rfl
  obtain ⟨pre,eq⟩ := suffix_eq p
  have pos' : (sites p)[(sites p).length - n]? = some s := by
    rw [eq,List.length_append,len,Nat.add_sub_assoc hn,
      List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact pos
  have bound : n ≤ f.messages.size := by
    rw [ok.count,eq,List.length_append,len]
    exact Nat.le_trans hn (Nat.le_add_left _ _)
  rw [← ok.frames.scheduled,List.length_map,List.getElem?_map] at pos'
  obtain ⟨a,read,rfl⟩ := Option.map_eq_some_iff.mp pos'
  have one := ok.frames.shaped (List.mem_of_getElem? read)
  rw [Array.length_toList,Array.getElem?_toList] at read
  rw [fromEnd?,ite_eq_left bound,read,Option.map_some]
  exact contents_of_fits _ _ one.shape

theorem TerminalSpec.extract (h : TerminalSpec f v) : terminal? f = some v := by
  simp only [terminal?,h.t.1,h.tDigest.1,h.e.1,h.eDigest.1,h.fold.1,h.work.1,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,← h.z]

/-- The positions and dimensions are consequences of the public schedule,
including the `t` segment separated from `e` by the previous sum-checks. -/
theorem terminal_of_parse (h : parse p bs = some f) :
    ∃ v, terminal? f = some v ∧ TerminalSpec f v := by
  obtain ⟨t,ht⟩ := suffix_read h 157 (.fields 1280) (by decide) rfl
  obtain ⟨td,htd⟩ := suffix_read h 156 .digest (by decide) rfl
  obtain ⟨e,he⟩ := suffix_read h 4 (.fields 320) (by decide) rfl
  obtain ⟨ed,hed⟩ := suffix_read h 3 .digest (by decide) rfl
  obtain ⟨fold,hf⟩ := suffix_read h 2 .fold (by decide) rfl
  obtain ⟨work,hw,_,hw'⟩ := suffix_read h 1 (.work 3) (by decide) rfl
  let out : Terminal := ⟨t,td,e,ed,fold,work,f.coordinates⟩
  have ok : TerminalSpec f out :=
    ⟨ht,htd,he,hed,hf,⟨hw,hw'⟩,rfl,(parse_valid h).decoded⟩
  exact ⟨out,ok.extract,ok⟩

theorem terminal_spec (h : parse p bs = some f) (read : terminal? f = some v) :
    TerminalSpec f v := by
  obtain ⟨u,eq,ok⟩ := terminal_of_parse h
  cases Option.some.inj (eq.symm.trans read)
  exact ok

theorem TerminalSpec.dimensions (h : TerminalSpec f v) :
    v.z.size = 256 * 64 ∧ v.z.size % 64 = 0 ∧
    v.z.size + v.e.size + v.t.size = 17984 ∧ f.response.size ≤ 24576 := by
  have rice := Rice.decode_valid h.rice
  rw [rice.count,h.e.2,h.t.2]
  exact ⟨rfl,rfl,rfl,rice.bytes⟩

theorem TerminalSpec.signed (h : TerminalSpec f v) {x : Int} (mem : x ∈ v.z) :
    -32768 ≤ x ∧ x ≤ 32767 :=
  (Rice.decode_bounds h.rice mem).1

theorem TerminalSpec.norm (h : TerminalSpec f v) :
    (v.z.toList.map (fun x => x.natAbs * x.natAbs)).sum ≤ 1668080247 := by
  rw [← Rice.normSq_eq]
  exact (Rice.decode_valid h.rice).norm

/-- The unsigned 128-bit checked multiplications and additions of the
direct verifier cannot overflow on an accepted terminal. -/
theorem TerminalSpec.noOverflow (h : TerminalSpec f v) :
    (∀ x ∈ v.z, x.natAbs * x.natAbs < 2^128) ∧
    (∀ n, ((v.z.toList.take n).map (fun x => x.natAbs * x.natAbs)).sum < 2^128) := by
  constructor
  · intro x mem
    have sign := h.signed mem
    have bound : x.natAbs ≤ 32768 := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul bound bound) (by decide)
  · intro n
    have all := h.norm
    rw [← List.take_append_drop n v.z.toList,List.map_append,List.sum_append_nat] at all
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) all) (by decide)

end Cryptix.CertiAkita.BookWire
