import Cryptix.CertiAkita.RootVerifier

/-!
# Source-level guarantee on the canonical certificate bytes

All statements in this file are deterministic. They quantify over both
oracle functions without any distributional premise. Recovery checks
the original verifier and every response before exposing any source.
-/

namespace Cryptix.CertiAkita.RootBatch

variable {q : Nat} [NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ)
  (cm : R q) (r : Point q) (v : Fin q) (cap k : Nat) (G : Draw p o.tries k)
  (bytes : ByteArray)

/-- The source opens both original payloads under the same setup and
evaluates to the claimed value. Its coefficients have the weak, scaled
bounds of the packing extractor. -/
structure Valid (out : Result p) : Prop where
  size : bytes.size = RootPacket.byteSize p o.tries k
  packet : verifyPacket p o cm r v cap k G bytes = true
  encoded : Wire.encodeOpening p o out.original = some (RootPacket.prefix p o.tries bytes)
  accepted : Wire.verifyOpeningBytes p o cm r v (RootPacket.prefix p o.tries bytes) = true
  weak : FoldExtract.WeakOpening p (statement cm r v cap out.original) out.paths out.source
  commitment : p.payload (fun i => R.dot p.width (R.pair p.setup) (out.source.block i)) = cm
  payload : p.payload (fun i => Source.project p.n r.pos (out.source.block i)) =
    out.original.proof.opening
  evaluation : Params.value out.source.table r = v

theorem extract_sound {out : Result p}
    (h : extract? p o cm r v cap k G bytes = some out) :
    Valid p o cm r v cap k G bytes out := by
  obtain ⟨d,hd,hc,ho,ha,hp⟩ := (extracted_iff ..).mp h
  obtain ⟨size,_,enc,_,adm⟩ := read_valid p o cm r v cap k _ d hd
  have hv : verifyPacket p o cm r v cap k G bytes = true := by
    rw [verifyPacket,hd]
    exact hc
  have weak : FoldExtract.WeakOpening p (statement cm r v cap out.original) out.paths
      out.source := by
    rw [ha,hp]
    exact recover_sound p _ _ _ _ _ adm.2.1
      ((checkAll_iff p cm r v cap o d.1 _ _ adm).mp hc) ho
  have both := FoldExtract.weak_payloads p _ _ _ weak
  exact ⟨size,hv,ha.symm ▸ enc,(verified_prefix p o cm r v cap k G bytes hv).2,weak,both.1,both.2,
    FoldExtract.weak_value p _ _ _ weak⟩

theorem covered_iff :
    verifyCovered p o cm r v cap k G bytes = true ↔
      ∃ out, extract? p o cm r v cap k G bytes = some out ∧
        Valid p o cm r v cap k G bytes out := by
  rw [verifyCovered,Option.isSome_iff_exists]
  exact ⟨fun ⟨out,h⟩ => ⟨out,h,extract_sound p o cm r v cap k G bytes h⟩,
    fun ⟨out,h,_⟩ => ⟨out,h⟩⟩

theorem covered_at {d : Data p k}
    (hd : read? p o cm r v cap k bytes = some d)
    (hv : verifyPacket p o cm r v cap k G bytes = true) :
    verifyCovered p o cm r v cap k G bytes = true ↔
      Covered p (coins p o cm r v k G d.1) := by
  rw [verifyPacket,hd,Option.any_some] at hv
  rw [← recover_isSome p (half q) _ d.2,verifyCovered,extract?,hd]
  simp only [Option.bind_eq_bind,Option.bind_some,hv,↓reduceIte]
  cases recover? p (half q) (coins p o cm r v k G d.1) d.2 <;> rfl

end Cryptix.CertiAkita.RootBatch
