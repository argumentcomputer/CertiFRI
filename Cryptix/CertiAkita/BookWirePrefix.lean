import Cryptix.CertiAkita.Fp128Wire

/-!
# The scheduled prefix of a direct v8 opening

The public schedule fixes every site, including zero-length field groups.
Each recorded offset is relative to the first byte of the opening proof.
Re-encoding is checked one message at a time, without constructing a second
copy of the entire proof. The prefix theorem removes offsets, site tags and
all other parser metadata from the expression for the bytes on the wire.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookWire

open Fp128 (le)
open Fp128.Wire (Frame Message Site readFrame)

/-- Unsigned LEB128 for a word. Ten groups suffice for every 64-bit nonce.
The fold-response nonce uses a smaller bound, checked by the site. -/
def nonceBytes (v : Nat) : ByteArray := emit 10 v .empty
where
  emit : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | n+1, x, acc =>
      if x < 128 then acc.push x.toUInt8
      else emit n (x / 128) (acc.push ((x % 128 + 128).toUInt8))

def messageBytes : Message → ByteArray
  | .fields xs => xs.foldl (fun bs x => bs ++ le 16 x.val) ByteArray.empty
  | .nonce x => nonceBytes x
  | .digest bs => bs

def fits : Site → Message → Bool
  | .fields n, .fields xs => xs.size == n
  | .fold, .nonce x => decide (x < 2^12)
  | .work bits, .nonce x => decide (bits ≤ 57 ∧ x < 2^(bits+7))
  | .digest, .digest bs => bs.size == 32
  | _, _ => false

/-- The executable reader, its selected dimensions, and the exact slice
of the proof represented by one message. -/
structure At (bs : ByteArray) (i : Nat) (s : Site) (f : Frame) : Prop where
  read : readFrame bs i s = some f
  site : f.site = s
  shape : fits s f.message = true
  offset : f.offset = i
  ordered : i ≤ f.stop
  bound : f.stop ≤ bs.size
  bytes : bs.extract i f.stop = messageBytes f.message

/-- All sites are visited in order. The two cursors delimit [i,j). -/
inductive Prefix (bs : ByteArray) : Nat → List Site → List Frame → Nat → Prop
  | nil (i : Nat) : Prefix bs i [] [] i
  | cons {i j : Nat} {s : Site} {ss : List Site} {f : Frame} {fs : List Frame}
      (one : At bs i s f) (rest : Prefix bs f.stop ss fs j) :
      Prefix bs i (s :: ss) (f :: fs) j

def encodeMessages : List Message → ByteArray
  | [] => .empty
  | m :: ms => messageBytes m ++ encodeMessages ms

variable {bs : ByteArray} {i j : Nat} {ss : List Site} {fs : List Frame}

theorem Prefix.scheduled (h : Prefix bs i ss fs j) : fs.map Frame.site = ss := by
  induction h with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons, one.site, ih]

theorem Prefix.count (h : Prefix bs i ss fs j) : fs.length = ss.length := by
  simpa only [List.length_map] using congrArg List.length h.scheduled

theorem Prefix.shaped (h : Prefix bs i ss fs j) {f : Frame} (mem : f ∈ fs) :
    At bs f.offset f.site f := by
  induction h with
  | nil => contradiction
  | cons one _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [one.offset,one.site]
      exact one
    · exact ih mem

theorem Prefix.ordered (h : Prefix bs i ss fs j) : i ≤ j := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons one _ ih => exact Nat.le_trans one.ordered ih

theorem Prefix.encoded (h : Prefix bs i ss fs j) :
    bs.extract i j = encodeMessages (fs.map Frame.message) := by
  induction h with
  | nil => simp [encodeMessages]
  | @cons i j s ss f fs one rest ih =>
    rw [ByteArray.extract_eq_extract_append_extract f.stop one.ordered rest.ordered, one.bytes,
      ih, List.map_cons, encodeMessages]

private def checked? (bs : ByteArray) (i : Nat) (s : Site) : Option Frame := do
  let f ← readFrame bs i s
  if f.site = s ∧ fits s f.message = true ∧ f.offset = i ∧ i ≤ f.stop ∧ f.stop ≤ bs.size ∧
      bs.extract i f.stop = messageBytes f.message then some f else none

private theorem checked_valid {s : Site} {f : Frame} (h : checked? bs i s = some f) :
    At bs i s f := by
  unfold checked? at h
  obtain ⟨g,read,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok <;> try contradiction
  next good =>
    cases ok
    obtain ⟨site,shape,off,ord,bound,bytes⟩ := good
    exact ⟨read,site,shape,off,ord,bound,bytes⟩

private def scan (bs : ByteArray) : List Site → Nat → Array Frame → Option (Array Frame × Nat)
  | [], i, acc => some (acc,i)
  | s :: ss, i, acc =>
    match checked? bs i s with
    | none => none
    | some f => scan bs ss f.stop (acc.push f)

private theorem scan_valid {acc out : Array Frame} (h : scan bs ss i acc = some (out,j)) :
    ∃ tail, out.toList = acc.toList ++ tail ∧ Prefix bs i ss tail j := by
  induction ss generalizing i acc with
  | nil =>
    rw [scan] at h
    cases h
    exact ⟨[],by simp,.nil _⟩
  | cons s ss ih =>
    rw [scan] at h
    split at h <;> try contradiction
    next f hf =>
      obtain ⟨tail,eq,rest⟩ := ih h
      exact ⟨f :: tail,by simp [eq],.cons (checked_valid hf) rest⟩

/-- Decode only the positions fixed by the schedule. The returned cursor
points to the four-byte terminal length, which is checked separately. -/
def readPrefix (ss : List Site) (bs : ByteArray) : Option (Array Frame × Nat) :=
  scan bs ss 0 (Array.mkEmpty ss.length)

theorem readPrefix_valid {out : Array Frame} (h : readPrefix ss bs = some (out,j)) :
    Prefix bs 0 ss out.toList j := by
  obtain ⟨tail,eq,pre⟩ := scan_valid h
  change out.toList = tail at eq
  exact eq.symm ▸ pre

private theorem checked_of_at {s : Site} {f : Frame} (h : At bs i s f) :
    checked? bs i s = some f := by
  have ok : f.site = s ∧ fits s f.message = true ∧ f.offset = i ∧ i ≤ f.stop ∧
      f.stop ≤ bs.size ∧ bs.extract i f.stop = messageBytes f.message :=
    ⟨h.site,h.shape,h.offset,h.ordered,h.bound,h.bytes⟩
  simp only [checked?, h.read, Option.bind_eq_bind, Option.bind_some, ok, and_true, ↓reduceIte]

private theorem scan_of_prefix (h : Prefix bs i ss fs j) (acc out : Array Frame)
    (eq : out.toList = acc.toList ++ fs) : scan bs ss i acc = some (out,j) := by
  induction h generalizing acc with
  | nil =>
    have same : out = acc := Array.toList_inj.mp (by simpa using eq)
    rw [scan,same]
  | cons one _ ih =>
    rw [scan,checked_of_at one]
    exact ih _ (by simp [eq])

theorem readPrefix_iff {out : Array Frame} :
    readPrefix ss bs = some (out,j) ↔ Prefix bs 0 ss out.toList j :=
  ⟨readPrefix_valid,fun h => scan_of_prefix h (Array.mkEmpty ss.length) out rfl⟩

end Cryptix.CertiAkita.BookWire
