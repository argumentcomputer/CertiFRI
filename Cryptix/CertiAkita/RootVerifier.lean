import Cryptix.CertiAkita.RootBase
import Cryptix.CertiAkita.RootPacket
import Cryptix.CertiAkita.RootPairs

/-!
# Public root disclosure and straight-line recovery

The additional vectors are checked against a single authenticated pair
of paths. Verification does not assume a pair exists at every coordinate.
The extractor reports failure if the observed slots have insufficient
coverage. Anyone holding the packet can run the extractor.
-/

namespace Cryptix.CertiAkita.RootBatch

variable {q : Nat} [NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ)
  (cm : R q) (r : Point q) (v : Fin q) (cap k : Nat)

abbrev Data := Base p × (Fin k → FoldExtract.Response p)

def read? (bytes : ByteArray) : Option (Data p k) := do
  if k = 0 then none else
    let packet ← RootPacket.decode? p o.tries k bytes
    let b ← prepare? p cm r v cap o packet.1
    return (b,packet.2)

def coins (G : Draw p o.tries k) (b : Base p) :=
  challenges p k G (request p cm r v o b)

def verifyPacket (G : Draw p o.tries k) (bytes : ByteArray) : Bool :=
  (read? p o cm r v cap k bytes).any fun d =>
    checkAll p cm r v cap d.1 (coins p o cm r v k G d.1) d.2

structure Result (p : Params q) where
  original : Opening q
  paths : FoldExtract.Paths p
  source : FoldExtract.Opening p

def extract? (G : Draw p o.tries k) (bytes : ByteArray) : Option (Result p) := do
  let d ← read? p o cm r v cap k bytes
  let cs := coins p o cm r v k G d.1
  if checkAll p cm r v cap d.1 cs d.2 then
    let out ← recover? p (half q) cs d.2
    return ⟨d.1.opening,FoldRows.paths p d.1.table,out⟩
  else none

/-- An optional stricter check also requires successful source recovery. -/
def verifyCovered (G : Draw p o.tries k) (bytes : ByteArray) :=
  (extract? p o cm r v cap k G bytes).isSome

theorem read_iff (bytes : ByteArray) (d : Data p k) :
    read? p o cm r v cap k bytes = some d ↔
      k ≠ 0 ∧ RootPacket.decode? p o.tries k bytes = some (d.1.opening,d.2) ∧
      prepare? p cm r v cap o d.1.opening = some d.1 := by
  unfold read?
  split
  · next h => simp [h]
  · next h =>
    constructor
    · intro hd
      obtain ⟨⟨a,z⟩,ha,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp hd
      cases he
      obtain rfl := (prepared p cm r v cap o a b hb).1
      exact ⟨h,ha,hb⟩
    · rintro ⟨_,ha,hb⟩
      exact Option.bind_eq_some_iff.mpr ⟨_,ha,Option.bind_eq_some_iff.mpr ⟨_,hb,rfl⟩⟩

theorem read_valid (bytes : ByteArray) (d : Data p k)
    (h : read? p o cm r v cap k bytes = some d) :
    bytes.size = RootPacket.byteSize p o.tries k ∧
    RootPacket.encode? p o.tries k (d.1.opening,d.2) = some bytes ∧
    Wire.encodeOpening p o d.1.opening = some (RootPacket.prefix p o.tries bytes) ∧
    p.verifyOpening o cm r v d.1.opening = true ∧
    admissible p cm r v cap o d.1.opening d.1.table := by
  obtain ⟨_,dec,base⟩ := (read_iff ..).mp h
  obtain ⟨_,ok,_,_,good⟩ := prepared p cm r v cap o _ _ base
  exact ⟨RootPacket.decode_size _ _ _ _ _ dec, RootPacket.encode_decode _ _ _ _ _ dec,
    Wire.encode_decode_opening _ _ _ _ (RootPacket.decode_prefix p o k _ _ dec),ok,good⟩

theorem verified_prefix (G : Draw p o.tries k) (bytes : ByteArray)
    (h : verifyPacket p o cm r v cap k G bytes = true) :
    bytes.size = RootPacket.byteSize p o.tries k ∧
    Wire.verifyOpeningBytes p o cm r v (RootPacket.prefix p o.tries bytes) = true := by
  rw [verifyPacket, Option.any_eq_true] at h
  obtain ⟨d,hd,_⟩ := h
  obtain ⟨size,_,enc,verified,_⟩ := read_valid p o cm r v cap k _ d hd
  exact ⟨size,(Wire.verifyOpeningBytes_iff ..).mpr ⟨_,enc,verified⟩⟩

theorem accepted_iff (G : Draw p o.tries k) (bytes : ByteArray) :
    verifyPacket p o cm r v cap k G bytes = true ↔
      ∃ d, read? p o cm r v cap k bytes = some d ∧
        ∀ i, FoldExtract.Branch p (statement cm r v cap d.1.opening)
          (FoldRows.paths p d.1.table) (coins p o cm r v k G d.1 i) (d.2 i) := by
  rw [verifyPacket, Option.any_eq_true]
  apply exists_congr
  intro d
  exact and_congr_right fun hd => checkAll_iff p cm r v cap o d.1 _ _
    (read_valid p o cm r v cap k _ d hd).2.2.2.2

theorem extracted_iff (G : Draw p o.tries k) (bytes : ByteArray) (out : Result p) :
    extract? p o cm r v cap k G bytes = some out ↔
      ∃ d, read? p o cm r v cap k bytes = some d ∧
        checkAll p cm r v cap d.1 (coins p o cm r v k G d.1) d.2 = true ∧
        recover? p (half q) (coins p o cm r v k G d.1) d.2 = some out.source ∧
        out.original = d.1.opening ∧ out.paths = FoldRows.paths p d.1.table := by
  unfold extract?
  constructor
  · intro h
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    next hc =>
      obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact ⟨d,hd,hc,ha,rfl,rfl⟩
  · rintro ⟨d,hd,hc,ha,e₁,e₂⟩
    refine Option.bind_eq_some_iff.mpr ⟨d,hd,?_⟩
    dsimp only
    rw [ite_eq_left hc]
    refine Option.bind_eq_some_iff.mpr ⟨_,ha,?_⟩
    rw [← e₁,← e₂]
    rfl

end Cryptix.CertiAkita.RootBatch
