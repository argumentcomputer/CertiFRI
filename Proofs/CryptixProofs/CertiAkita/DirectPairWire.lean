import CryptixProofs.CertiAkita.DirectPairWirePayload

/-!
# A fixed, injective output format for paired comparison evidence

The two header bits encode absence as 00, a digest pair as 10 and
a row pair as 11, in wire order. Absent values take a full all-zero
word. The 48-bit bound also accommodates signed responses.
Invalid dimensions, overlong messages and out-of-range metadata
have no encoding. The circuit therefore fixes its output before any
particular evidence or winning predicate is chosen.
-/

namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F)
open Meter (Word)
open QuadSuccessor (Columns)

namespace Wire

def Fits : Option Output → Prop
  | none => True
  | some (.digest tag l r) => DigestFits tag l r
  | some (.row _ d n b _ _) => RowFits d n b

instance (v : Option Output) : Decidable (Fits v) := by
  rcases v with _|(_|_) <;> rw [Fits] <;> infer_instance

def flags : Option Output → Word 2
  | none => ![false,false]
  | some (.digest _ _ _) => ![true,false]
  | some (.row _ _ _ _ _ _) => ![true,true]

def body : Option Output → Word dataBits
  | none => fun _ => false
  | some (.digest tag l r) => digest tag l r
  | some (.row wide d n b x y) => row wide d n b x y

def word (v : Option Output) : Word (2+dataBits) := cat (flags v) (body v)

theorem word_unique {x y : Option Output} (hx : Fits x) (hy : Fits y)
    (same : word x = word y) : x = y := by
  obtain ⟨head,content⟩ := halves same
  have present := congrFun head 0
  have kind := congrFun head 1
  rcases x with _|(_|_) <;> rcases y with _|(_|_)
  · rfl
  · cases present
  · cases present
  · cases present
  · exact congrArg some (digest_unique hx hy content)
  · cases kind
  · cases present
  · cases kind
  · exact congrArg some (row_unique hx hy content)

def code (v : Option Output) : Option (Word (2+dataBits)) :=
  if Fits v then some (word v) else none

theorem code_eq {v : Option Output} {w : Word (2+dataBits)} :
    code v = some w ↔ Fits v ∧ word v = w := by
  unfold code
  split <;> simp_all

theorem unique {x y : Option Output} {w : Word (2+dataBits)}
    (left : code x = some w) (right : code y = some w) : x = y := by
  obtain ⟨hx,ex⟩ := code_eq.mp left
  obtain ⟨hy,ey⟩ := code_eq.mp right
  exact word_unique hx hy (ex.trans ey.symm)

end Wire

def witnessFormat : Meter.Output (Option Output) :=
  ⟨2 + Wire.dataBits,Wire.code,Wire.unique⟩

theorem witnessFormat_width : witnessFormat.width = 2147483747 := rfl

theorem witness_representable (v : Option Output) :
    (∃ w, witnessFormat.code v = some w) ↔ Wire.Fits v := by
  constructor
  · rintro ⟨w,ok⟩
    exact (Wire.code_eq.mp ok).1
  · exact fun ok => ⟨_,Wire.code_eq.mpr ⟨ok,rfl⟩⟩

theorem witness_none : witnessFormat.code none = some (fun _ => false) := by
  change Wire.code none = some (fun _ => false)
  rw [Wire.code_eq]
  refine ⟨trivial,?_⟩
  funext i
  refine Fin.addCases (m:=2) (n:=Wire.dataBits) ?_ ?_ i
  · intro j
    rw [Wire.word,Wire.cat,Fin.append_left]
    fin_cases j <;> rfl
  · intro j
    rw [Wire.word,Wire.cat,Fin.append_right]
    rfl

theorem witness_row (wide : Bool) {d n b : ℕ} (x y : Columns d n)
    (room : Wire.RowFits d n b) :
    ∃ w, witnessFormat.code (some (.row wide d n b x y)) = some w :=
  (witness_representable _).mpr room

theorem witness_digest (tag l r : ByteArray) (room : Wire.DigestFits tag l r) :
    ∃ w, witnessFormat.code (some (.digest tag l r)) = some w :=
  (witness_representable _).mpr room

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
