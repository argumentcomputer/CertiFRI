import CryptixProofs.CertiAkita.BlindedHopWeighted
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound

/-!
# Binding the M22 outer AIR to the weighted WHIR opening

The low-level envelope is supplied under an externally fixed context.
No production header or profile dispatch is changed here. The two
sections must carry the same root. The weighted WHIR mask target is
the next canonical field element after that root.
-/

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air

def layout := Hop4ZkMaskLayout.build cert.params.logNumRows

theorem layout_ok : validateHop4ZkLayout cert.params = some layout := by rfl

theorem shape :
    let p := cert.params
    layout.layers.size = 12 ∧ layout.totalSlots = 982 ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor + 5 * (p.oodSamples + 8) + layout.totalSlots = 2016 ∧
    2016 ≤ 2 ^ p.logNumRows ∧ layout.totalSlots < 2 ^ (p.numRounds * p.foldingFactor) := by
  decide +kernel

theorem mask_at {H : WhirHashOracle} {p : WhirParams} {point targets : Array GoldilocksExt5}
    {em : ExtraMaskOpening} {proof : ByteArray} {root : Digest64} {mask : GoldilocksExt5}
    (h : Started H p point targets em proof root mask) :
    proofRoot0 proof = some root ∧ 108 ≤ proof.size ∧
    GoldilocksExt5.ofBytesAt? proof 68 = some mask := by
  obtain ⟨c₁,c₂,_,_,_,_,_,_,_,_,_,_,_,_,rd,rm,_⟩ := h
  refine ⟨by rw [proofRoot0,rd]; rfl,?_⟩
  unfold TwoCursor.readFrontDigest64 at rd
  obtain ⟨⟨c,bs⟩,rc,rd⟩ := Option.bind_eq_some_iff.mp rd
  obtain ⟨v,_,rd⟩ := Option.bind_eq_some_iff.mp rd
  cases rd
  unfold TwoCursor.readFrontBytes at rc
  split at rc
  · cases rc
    unfold TwoCursor.readFrontExt5 at rm
    split at rm
    · next ok =>
      obtain ⟨e,read,eq⟩ := Option.bind_eq_some_iff.mp rm
      cases eq
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨ok.1,read⟩
    · cases rm
  · cases rc

private theorem preserve_size {β : Type} (g : β → Nat) (l : List Nat) (init : β)
    (f : β → Nat → β) (step : ∀ b i, g (f b i) = g b) :
    g (l.foldl f init) = g init := by
  induction l generalizing init with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih, step]

private theorem sum_size (ws : Array GoldilocksExt5) (idx num deg : Nat) (s : GoldilocksExt5) :
    (addZookSumWeights ws idx num deg s).size = ws.size := by
  unfold addZookSumWeights
  split
  · rw [Array.size_set!]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  refine (preserve_size Array.size _ _ _ ?_).trans (Array.size_set! ws _ _)
  intro _ _
  exact Array.size_set! _ _ _

private theorem id_pure {α : Type} (a : α) : Id.run (pure a) = a := rfl

private theorem eval_size (ws : Array GoldilocksExt5) (idx deg : Nat)
    (pt : Array GoldilocksExt5) (s : GoldilocksExt5) :
    (addZookEvalWeights ws idx deg pt s).size = ws.size := by
  simp only [addZookEvalWeights, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, id_pure]
  refine (preserve_size Array.size _ _ _ ?_).trans (Array.size_set! ws _ _)
  intro _ _
  refine preserve_size (fun b : Array GoldilocksExt5 × GoldilocksExt5 => b.1.size) _ _ _ ?_
  intro _ _
  exact Array.size_set! _ _ _

private theorem spill_size (ws : Array GoldilocksExt5) (l : Hop4ZkMaskLayout)
    (i : Nat) (r : GoldilocksExt5) (pt : Array GoldilocksExt5) (x y z s : GoldilocksExt5) :
    (addGkrSpillWeights ws l i r pt x y z s).size = ws.size := by
  unfold addGkrSpillWeights
  split
  · exact Array.size_set! ..
  dsimp only
  split <;> simp only [Array.size_set!]

theorem mask_size (l : Hop4ZkMaskLayout) (rat : GoldilocksExt5) (recs : Array GkrZkLayerRecord)
    (rLu : Array GoldilocksExt5) (y a b off : GoldilocksExt5) (za : Array GoldilocksExt5)
    (value offset : GoldilocksExt5) (zs : Array GoldilocksExt5) (ev eta : GoldilocksExt5) :
    (buildHop4ZkMaskBatch l rat recs rLu y a b off za value offset zs ev eta).1.size =
      l.totalSlots := by
  simp only [buildHop4ZkMaskBatch, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, id_pure, sum_size, eval_size, spill_size]
  refine (preserve_size
    (fun b : Array GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 => b.1.size)
      _ _ _ ?_).trans ?_
  · intro _ _
    simp only [sum_size,eval_size,spill_size]
  · exact Array.size_replicate

private theorem proceed {α : Type} {bad : Bool} {next : Option α} {a : α}
    (h : (if bad then failure else next) = some a) : bad ≠ true ∧ next = some a := by
  split at h
  · cases h
  · exact ⟨by assumption,h⟩

/-- Read the root and the non-unit MSB coordinate from the actual
accepted AIR computation for both CoreChipAir and WhirVerAir. -/
theorem air_start {H : WhirHashOracle}
    {evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5}
    {evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5)}
    {p : WhirParams} {l : Hop4ZkMaskLayout} {pub air : ByteArray}
    {entries : Array SignedPubEntry} {outer : OuterAirZkResult}
    (h : verifyAirSectionZkWithSpec H evalAir evalLeaves p l pub entries air = some outer) :
    proofRoot0 air = some outer.root0 ∧ outer.extraMask.msbCoord ≠ GoldilocksExt5.one ∧
    outer.extraMask.msbWeights.size = l.totalSlots := by
  unfold verifyAirSectionZkWithSpec at h
  split at h
  · cases h
  obtain ⟨⟨mode,c₀⟩,header,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hm,h⟩ := proceed h
  ·
    have modezk : mode = .zk := by simpa using hm
    subst mode
    have hc₀ := ((twoCursor_init_zk_iff _ _).mp header).2.2.2.2.2
    obtain ⟨⟨c₁,root⟩,rd,h⟩ := Option.bind_eq_some_iff.mp h
    rw [hc₀] at rd
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_,_,_,_,_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,h⟩ := proceed h
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    iterate 4 obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_,_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_,_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,h⟩ := proceed h
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    iterate 4 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    iterate 8 obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_,_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_,zm,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨good,h⟩ := proceed h
    ·
      obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨_,_,_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      iterate 2 obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,h⟩ := proceed h
      injection h with out
      rw [← out]
      refine ⟨by rw [proofRoot0,rd]; rfl,show zm ≠ GoldilocksExt5.one by simpa using good,?_⟩
      -- The four claimed values occur only in the second projection.
      -- The weight vector is definitionally independent of them.
      exact mask_size (off := 0) (ev := 0) (offset := 0) (value := 0) ..

/-- The same parsed root occurs in both sections. The canonical mask
target read at offset 68 of the WHIR section participates in the actual
initial scalar. All 982 sparse weights come from the selected AIR. -/
def Linked (H : WhirHashOracle) (air body : ByteArray)
    (outer : OuterAirZkResult) (mask : GoldilocksExt5) : Prop :=
  proofRoot0 air = some outer.root0 ∧ proofRoot0 body = some outer.root0 ∧
  108 ≤ body.size ∧ GoldilocksExt5.ofBytesAt? body 68 = some mask ∧
  outer.zWhir.size = 22 ∧ outer.targetsExt.size = 20 ∧ outer.extraMask.rDots.size = 20 ∧
  outer.extraMask.msbCoord ≠ GoldilocksExt5.one ∧ outer.extraMask.msbWeights.size = 982 ∧
  verifyWhirZkWithWeightWith H cert.params outer.zWhir outer.targetsExt
    (some outer.extraMask) body = some (outer.root0,mask) ∧
  Started H cert.params outer.zWhir outer.targetsExt outer.extraMask body outer.root0 mask

private theorem link {H : WhirHashOracle} {air body : ByteArray} {outer : OuterAirZkResult}
    {mask : GoldilocksExt5}
    (a : proofRoot0 air = some outer.root0 ∧ outer.extraMask.msbCoord ≠ GoldilocksExt5.one ∧
      outer.extraMask.msbWeights.size = layout.totalSlots)
    (w : verifyWhirZkWithWeightWith H cert.params outer.zWhir outer.targetsExt
      (some outer.extraMask) body = some (outer.root0,mask)) : Linked H air body outer mask := by
  obtain ⟨_,_,_,pt,targets,dots,_⟩ :=
    p1_2_verifyWhirZkWithWeight_extraMask_guards _ _ _ _ _ _ _ _ w
  have start := started (by decide) w
  obtain ⟨root,size,read⟩ := mask_at start
  exact ⟨a.1,root,size,read,pt,targets,dots,a.2.1,a.2.2.trans shape.2.1,w,start⟩

theorem program {H : WhirHashOracle} {cfg : CoreProgramConfig}
    {vk claim prev : Digest64} {env : ByteArray}
    (run : verifyBoundHop4ZkForProgWith H cfg cert.params vk claim prev env = true) :
    cfg.isValid = true ∧ ∃ air body outer mask,
      unpackAirEnvelope env .zk = some (air,body) ∧
      verifyAirSectionZkWith H cert.params layout (hop4PubIoBytes vk claim prev)
        (hop4SignedPubEntries cfg vk claim prev) air = some outer ∧
      Linked H air body outer mask := by
  obtain ⟨ok,l,air,body,outer,mask,hl,unpack,ha,hw⟩ :=
    verifyBoundHop4ZkForProgWith_binds_root0_and_whir H cfg cert.params vk claim prev env run
  cases Option.some.inj (layout_ok.symm.trans hl)
  refine ⟨ok,air,body,outer,mask,unpack,ha,link ?_ hw⟩
  unfold verifyAirSectionZkWith at ha
  exact air_start ha

theorem whir_verifier {H : WhirHashOracle} {cfg : WhirVerConfig}
    {vk claim prev : Digest64} {env : ByteArray} {bridge : Option Digest64}
    (run : verifyBoundHop4ZkForWhirVerWith H cfg cert.params vk claim prev env bridge = true) :
    cfg.isValid = true ∧ ∃ air body outer mask,
      unpackAirEnvelope env .zk = some (air,body) ∧
      verifyWhirVerAirSectionZkWith H cfg.phaseTable cert.params layout
        (hop4PubIoBytesOpt vk claim prev bridge)
        (hop4WhirVerSignedPubEntriesOpt cfg vk claim prev bridge) air = some outer ∧
      Linked H air body outer mask := by
  obtain ⟨ok,l,air,body,outer,mask,hl,unpack,ha,hw⟩ :=
    verifyBoundHop4ZkForWhirVerWith_binds_root0_and_whir H cfg cert.params vk claim prev env bridge run
  cases Option.some.inj (layout_ok.symm.trans hl)
  refine ⟨ok,air,body,outer,mask,unpack,ha,link ?_ hw⟩
  unfold verifyWhirVerAirSectionZkWith at ha
  exact air_start ha

end Cryptix.CertiAkita.BlindedHop.Weighted
