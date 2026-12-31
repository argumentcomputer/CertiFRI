import Cryptix.CertiAkita.ShellMessageKey
import Cryptix.CertiAkita.PairedPublicWire

/-!
# A bounded, canonical parent label for a shallow shell

The application fixes the plan and a maximum byte length. Every
prefix byte, including a trailing zero, is part of the message. The
encoder accepts empty prefixes and prefixes at the inclusive maximum.
All matrix comparisons that are fixed before the child draw may be
computed from the decoded level, claim, commitment and prefix.

This internal hash preimage has no APQ2 envelope or Ix dispatch tag.
-/

namespace Cryptix.CertiAkita.Shallow.ShellMessage

open Cryptix.CertiBlake2b
open Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired

/-- A finite byte string of length at most cap, including its exact
length. The coordinate type has no alternative representations. -/
abbrev Prefix (cap : Nat) := Σ n : Fin (cap+1), Fin n.val → Fin 256

variable {cap : Nat}

def Prefix.bytes (x : Prefix cap) : ByteArray :=
  ⟨Array.ofFn fun i => UInt8.ofFin (x.2 i)⟩

theorem Prefix.size (x : Prefix cap) : x.bytes.size = x.1.val := by
  simp [bytes,ByteArray.size]

theorem Prefix.bound (x : Prefix cap) : x.bytes.size ≤ cap := by
  rw [size]
  exact Nat.le_of_lt_succ x.1.isLt

theorem Prefix.injective {x y : Prefix cap} (eq : x.bytes = y.bytes) : x = y := by
  have length : x.1 = y.1 := Fin.ext (x.size.symm.trans
    ((congrArg ByteArray.size eq).trans y.size))
  obtain ⟨n,a⟩ := x
  obtain ⟨m,b⟩ := y
  change n = m at length
  subst m
  have same : a = b := by
    funext i
    have arrayEq := congrArg ByteArray.data eq
    change Array.ofFn (fun j => UInt8.ofFin (a j)) =
      Array.ofFn (fun j => UInt8.ofFin (b j)) at arrayEq
    have e := congrArg (fun v : Array UInt8 => v[i.val]?) arrayEq
    simp [i.isLt] at e
    exact congrArg UInt8.toFin e
  rw [same]

def prefix? (cap : Nat) (b : ByteArray) : Option (Prefix cap) :=
  if h : b.size ≤ cap then
    some ⟨⟨b.size,Nat.lt_succ_of_le h⟩,fun i => b[i.val].toFin⟩
  else none

theorem decoded {b : ByteArray} {x : Prefix cap} (read : prefix? cap b = some x) :
    x.bytes = b := by
  rw [prefix?] at read
  split at read
  · cases read
    apply ByteArray.ext
    apply Array.ext
    · simp only [Prefix.bytes,Array.size_ofFn]
      rfl
    · intro i hi _
      simp [Prefix.bytes]
      rfl
  · cases read

theorem prefix_iff (cap : Nat) (b : ByteArray) (x : Prefix cap) :
    prefix? cap b = some x ↔ x.bytes = b := by
  refine ⟨decoded,?_⟩
  rintro rfl
  have some : (prefix? cap x.bytes).isSome = true := by
    rw [prefix?,dite_eq_left x.bound]
    rfl
  obtain ⟨y,read⟩ := Option.isSome_iff_exists.mp some
  exact read.trans (congrArg Option.some (Prefix.injective (decoded read)))

abbrev Message (p : Plan) (cap : Nat) := Level p × Public.Statement × Prefix cap

def bounded (p : Plan) (cap : Nat) : Codec p (Message p cap) where
  level := Prod.fst
  statement := fun m => m.2.1
  prefixBytes := fun m => m.2.2.bytes
  unique := fun _ _ a b c => Prod.ext a (Prod.ext b (Prefix.injective c))

def message? (p : Plan) (cap : Nat) (level : Level p) (st : Public.Statement)
    (bs : ByteArray) : Option (Message p cap) :=
  (prefix? cap bs).map fun x => (level,st,x)

theorem message_iff (p : Plan) (cap : Nat) (level : Level p) (st : Public.Statement)
    (b : ByteArray) (m : Message p cap) :
    message? p cap level st b = some m ↔
      m.1 = level ∧ m.2.1 = st ∧ m.2.2.bytes = b := by
  rw [message?,Option.map_eq_some_iff]
  constructor
  · rintro ⟨x,read,rfl⟩
    exact ⟨rfl,rfl,decoded read⟩
  · rintro ⟨rfl,rfl,body⟩
    exact ⟨m.2.2,(prefix_iff ..).mpr body,rfl⟩

theorem payload (p : Plan) (m : Message p cap) (j : Index) :
    parentInput p (bounded p cap) m j =
      (Shallow.header p (m.1,j,.zero)).toBytes ++
        (Public.scopeBytes m.2.1 ++ m.2.2.bytes) := rfl

theorem parent_bound (p : Plan) (m : Message p cap) (j : Index) :
    (parentInput p (bounded p cap) m j).size ≤ 384+cap := by
  rw [parent_size]
  exact Nat.add_le_add_left m.2.2.bound _

private theorem split (b : ByteArray) (n : Nat) :
    b.extract 0 n ++ b.extract n b.size = b := by
  rw [ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
    ByteArray.extract_zero_max_size]

/-- Decode the parent preimage for the expected plan, level and lane.
Check the total byte bound before reading even the header. The scope
decoder checks all sixteen scalars for canonical representatives. -/
def read? (p : Plan) (cap : Nat) (level : Level p) (j : Index)
    (b : ByteArray) : Option (Message p cap) := do
  if b.size > 384 + cap then return ← none
  if b.extract 0 64 != (Shallow.header p (level,j,.zero)).toBytes then return ← none
  let rest := b.extract 64 b.size
  let st ← Public.readScope? (rest.extract 0 320)
  message? p cap level st (rest.extract 320 rest.size)

theorem read_iff (p : Plan) (cap : Nat) (level : Level p) (j : Index)
    (b : ByteArray) (m : Message p cap) :
    read? p cap level j b = some m ↔
      m.1 = level ∧ parentInput p (bounded p cap) m j = b := by
  constructor
  · intro h
    unfold read? at h
    split at h
    · cases h
    split at h
    · cases h
    next hdr =>
      have head := Decidable.byContradiction (show ¬b.extract 0 64 ≠
          (Shallow.header p (level,j,.zero)).toBytes by
        simpa only [bne_iff_ne] using hdr)
      obtain ⟨st,hs,hm⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hl,he,hb⟩ := (message_iff ..).mp hm
      refine ⟨hl,?_⟩
      rw [payload,hl,he,(Public.scope_iff ..).mp hs,hb,split,←head,split]
  · rintro ⟨rfl,rfl⟩
    have cut := (Shallow.header p (m.1,j,.zero)).toBytes_size.symm
    have cut' := (Public.scope_size m.2.1).symm
    have short := Nat.not_lt.mpr (parent_bound p m j)
    rw [payload] at short
    simp only [read?,payload,gt_iff_lt,short,ite_false,ByteArray.extract_append_eq_left cut,
      bne_iff_ne,ne_eq,not_true_eq_false,ByteArray.extract_append_eq_right cut ByteArray.size_append,
      ByteArray.extract_append_eq_left cut',ByteArray.extract_append_eq_right cut' ByteArray.size_append,
      (Public.scope_iff _ m.2.1).mpr rfl,bind,Option.bind_some]
    exact (message_iff ..).mpr ⟨rfl,rfl,rfl⟩

theorem read_parent (p : Plan) (m : Message p cap) (j : Index) :
    read? p cap m.1 j (parentInput p (bounded p cap) m j) = some m :=
  (read_iff ..).mpr ⟨rfl,rfl⟩

theorem framed_plan {M N : Type} {p r : Plan} {codec : Codec p M} {other : Codec r N}
    {x : Scalar p M} {y : Scalar r N} (eq : framed p codec x = framed r other y) :
    p = r := by
  rcases x with ⟨m|⟨l,d⟩,i⟩ <;> rcases y with ⟨n|⟨u,e⟩,j⟩
  · exact parent_plan p codec (other := other) (m := m) (n := n)
      (i := i) (j := j) (Prod.mk.inj eq).2
  · exact False.elim (separate (Prod.mk.inj eq).1)
  · exact False.elim (separate (Prod.mk.inj eq).1.symm)
  · exact Shallow.input_plan (x := (l,i,d)) (y := (u,j,e)) (Prod.mk.inj eq).2

end Cryptix.CertiAkita.Shallow.ShellMessage
