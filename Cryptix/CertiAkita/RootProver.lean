import Cryptix.CertiAkita.RootSound

/-!
# Producing a public root certificate

Generate each response from the same source polynomial. The initial
opening must already pass the terminal solve and authenticate the same
inner images and partials. Each extra vector has the honest coefficient
bound. No slot is skipped and there is no retry on the additional oracle.

The recovered source is public. This format is unsuitable for private
inputs or as a zero-knowledge wrapper.
-/

namespace Cryptix.CertiAkita.RootBatch

open FoldExtract (Challenge Response)

variable {q : Nat} [NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ)
  (f : Nat → Fin q) (r : Point q) (cap k : Nat) (G : Draw p o.tries k)

/-- The encoder reads each coordinate exactly once. A per-coordinate
lookup must not rebuild an entire matrix of responses. -/
def answers (cs : Fin k → Challenge p) (i : Fin k) : Response p :=
  FoldExtract.response p f (cs i)

def matchesSource (b : Base p) : Prop :=
  b.opening.proof.opening = p.opening f r ∧
  ∀ i, (FoldRows.paths p b.table).t i = p.inner f i.val ∧
       (FoldRows.paths p b.table).e i = p.partials f r i.val

instance (b : Base p) : Decidable (matchesSource p f r b) := by
  unfold matchesSource
  infer_instance

/-- Preserve the original, canonical opening between the four-byte
profile header and the k extra response vectors. -/
def augment? (bytes : ByteArray) : Option ByteArray := do
  if k = 0 ∨ cap < 2*p.count then none else
    let a ← Wire.decodeOpening p o bytes
    let b ← prepare? p (p.commit f) r (Params.value f r) cap o a
    if matchesSource p f r b then
      let cs := coins p o (p.commit f) r (Params.value f r) k G b
      return RootPacket.header ++ (bytes ++ RootPacket.extraBytes p k (answers p f k cs))
    else none

def prove? : Option ByteArray :=
  (Wire.openBytes? p o f r).bind (augment? p o f r cap k G)

/-- The per-slot conditions follow from the original source. -/
theorem source_branches (b : Base p) (hb : matchesSource p f r b)
    (valid : admissible p (p.commit f) r (Params.value f r) cap o b.opening b.table)
    (hcap : 2*p.count ≤ cap) (cs : Fin k → Challenge p) :
    checkAll p (p.commit f) r (Params.value f r) cap b cs (answers p f k cs) = true := by
  have paths : FoldRows.paths p b.table = FoldExtract.pathsOf p f r := by
    apply pathKey_injective
    funext i
    simp only [pathKey, (hb.2 i).1, (hb.2 i).2, FoldExtract.pathsOf]
  have auth := valid.2.2.2.1
  rw [checkAll_iff _ _ _ _ _ o _ _ _ valid]
  intro i
  rw [paths, statement, hb.1]
  exact FoldExtract.honest_branch p f r cap (cs i) auth.1 auth.2.1 auth.2.2.1 hcap

/-- Admission is independent of the extra oracle. -/
theorem augment_iff (bytes : ByteArray) :
    (augment? p o f r cap k G bytes).isSome = true ↔
      k ≠ 0 ∧ 2*p.count ≤ cap ∧ ∃ a b,
        Wire.decodeOpening p o bytes = some a ∧
        prepare? p (p.commit f) r (Params.value f r) cap o a = some b ∧
        matchesSource p f r b := by
  simp only [augment?, Option.isSome_iff_exists]
  split
  · next h => simp only [reduceCtorEq,exists_false,false_iff]; rintro ⟨hk,hc,_⟩; omega
  · next h =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨out,a,ha,b,hb,good⟩
      split at good <;> try contradiction
      exact ⟨by omega,by omega,a,b,ha,hb,by assumption⟩
    · rintro ⟨_,_,a,b,ha,hb,good⟩
      let cs := coins p o (p.commit f) r (Params.value f r) k G b
      refine ⟨RootPacket.header ++ (bytes ++ RootPacket.extraBytes p k (answers p f k cs)),
        a,ha,b,hb,?_⟩
      rw [ite_eq_left good]
      rfl

theorem generated (bytes out : ByteArray)
    (h : augment? p o f r cap k G bytes = some out) :
    let cm := p.commit f
    let v := Params.value f r
    RootPacket.prefix p o.tries out = bytes ∧
    verifyPacket p o cm r v cap k G out = true ∧
    ∃ b, let cs := coins p o cm r v k G b
         read? p o cm r v cap k out = some (b,answers p f k cs) := by
  unfold augment? at h
  split at h <;> try contradiction
  next hn =>
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    next good =>
      let cm := p.commit f
      let v := Params.value f r
      let cs := coins p o cm r v k G b
      let zs := answers p f k cs
      have enc := Wire.encode_decode_opening p o bytes a ha
      have hp : RootPacket.encode? p o.tries k (a,zs) = some out :=
        (RootPacket.encode_append p o k a zs bytes enc).trans h
      have hd := RootPacket.decode_encode _ _ _ _ _ hp
      have pre := RootPacket.decode_prefix p o k _ _ hd
      have same := Wire.encode_decode_opening p o _ _ pre
      have heq := Option.some.inj (same.symm.trans enc)
      have ⟨ho,_,_,_,adm⟩ := prepared p cm r v cap o a b hb
      have read : read? p o cm r v cap k out = some (b,zs) := by
        apply (read_iff ..).mpr
        exact ⟨by omega,by rw [ho]; exact hd,by rw [ho]; exact hb⟩
      refine ⟨heq,?_,b,read⟩
      rw [verifyPacket,read,Option.any_some]
      rw [← ho] at adm
      exact source_branches p o f r cap k b good adm (by omega) cs

/-- On the honest answers, the recovered digits coincide with those
of the supplied polynomial at every source block and every digit. -/
theorem original_digits (bytes out : ByteArray) (res : Result p)
    (h : augment? p o f r cap k G bytes = some out)
    (ext : extract? p o (p.commit f) r (Params.value f r) cap k G out = some res)
    (i : Fin p.count) (j : Fin p.width) :
    res.source.source i j = Source.block p.n f i.val j.val := by
  obtain ⟨_,_,b,hb⟩ := generated p o f r cap k G bytes out h
  obtain ⟨d,hd,_,recovered,_⟩ := (extracted_iff ..).mp ext
  obtain rfl := Option.some.inj (hd.symm.trans hb)
  have valid := (read_valid _ _ _ _ _ _ _ _ _ hd).2.2.2.2
  exact recover_honest p f (half q) _ valid.2.1 recovered i j

end Cryptix.CertiAkita.RootBatch
