import CryptixProofs.CertiAkita.V7PcsStep

/-!
# Recovering the pinned opening layout before the PCS queries

The header supplies the stage-one root, activity mask and trace heights.
The remaining roots and the pin and evaluation challenges determine the
entire opening layout including the length of the values vector. The
values themselves and all opening paths are absent from this layout.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RecoverLayout

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard)
open PcsStep (Frame frame)

def shape (s : System5) (h : Header) := starkShapePinned s 5 h.active h.logDegrees

def roots (s : System5) (h : Header) (second quotient : Digest64) :=
  #[h.stage1Commit,second,quotient] ++
    match s.preprocessedCommit with
    | some d => #[d]
    | none => #[]

def points (s : System5) (h : Header) (z ζ : GoldilocksExt5) :=
  shapePointsP (F := Goldilocks) (shape s h) ζ z

def count (s : System5) (h : Header) := (claimRefs s.fri.logBlowup (shape s h)).length

theorem exact_count {f : Frame} (ok : f.Shape) :
    f.values.size = (claimRefs f.params.logBlowup f.shape).length := by
  simp only [Frame.Shape,shapeOkMultiArity,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1.1.1.1.1.1.2

structure Layout (f : Frame) (s : System5) (h : Header) (second quotient : Digest64)
    (z ζ : GoldilocksExt5) : Prop where
  shape_eq : f.shape = shape s h
  arities_eq : f.arities = scheduleOfShape s.fri (shape s h)
  points_eq : f.points = points s h z ζ
  roots_eq : f.roots = roots s h second quotient
  length_eq : f.values.size = count s h

variable {sys : System5} {b : BatchBounds} {vk vk' : Digest64} {a a' : V7.Sponge.Attempt}
    {H H' : WireHash.Table} {hdr : Header} {π π' : Shard}

attribute [local irreducible] DrawPins.first DrawPins.main

theorem recover (fixed : sys.FixedOk)
    (yes : WireHash.execute sys vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π) :
    Layout (frame sys vk a H 0 π) sys hdr π.stage2Commit π.quotientCommit
      (DrawPins.first sys vk a H) (DrawPins.main sys vk a H 0 π).zeta := by
  obtain ⟨_,pins,checks,_⟩ := DrawPins.sampled_checks yes
  obtain ⟨ok,active,root,logs,_⟩ := checks 0 hdr π hh hp
  have layout : (frame sys vk a H 0 π).shape = shape sys hdr := by
    rw [PcsStep.shape yes hh hp fixed,shape,active,logs]
    rfl
  have valid : shardPinsOk sys π.active (a.pinned.getD 0 #[]) = true := by
    simp only [pinsOk,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at pins
    have head : 0 < a.pinned.size := pins.1.symm ▸ (Array.getElem?_eq_some_iff.mp hh).choose
    have pair : (hdr,a.pinned.getD 0 #[]) ∈ a.batch.preamble.headers.toList.zip a.pinned.toList := by
      refine List.mem_iff_getElem?.mpr ⟨0,?_⟩
      rw [List.getElem?_zip_eq_some,Array.getElem?_toList,Array.getElem?_toList,
        Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem head,Option.getD_some]
      exact ⟨hh,rfl⟩
    rw [← active]
    exact pins.2 _ pair
  refine ⟨layout,?_,?_,?_,?_⟩
  · rw [Frame.arities,layout]
    rfl
  · rw [points,shape,active,logs]
    exact claimPoints_openingClaimsPinned sys π ok fixed _ _ _ valid
  · rw [roots,root]
    refine (commitments_openingClaimsPinned sys π
      (DrawPins.main sys vk a H 0 π).zeta (DrawPins.first sys vk a H) (a.pinned.getD 0 #[])).trans ?_
    cases sys.preprocessedCommit <;> rfl
  · have form := ((frame sys vk a H 0 π).passed (PcsStep.passed yes hh hp)).1
    rw [exact_count form,layout]
    rfl

theorem layout (key : FixedKey.check (Profile.capped sys) b = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π)
    (yes' : WireHash.execute (Profile.capped sys) vk' a' H' = true)
    (hh' : a'.batch.preamble.headers[0]? = some hdr) (hp' : a'.batch.proofs[0]? = some π')
    (stage2 : π.stage2Commit = π'.stage2Commit)
    (quot : π.quotientCommit = π'.quotientCommit)
    (z : DrawPins.first (Profile.capped sys) vk a H =
      DrawPins.first (Profile.capped sys) vk' a' H')
    (ζ : (DrawPins.main (Profile.capped sys) vk a H 0 π).zeta =
      (DrawPins.main (Profile.capped sys) vk' a' H' 0 π').zeta) :
    let f := frame (Profile.capped sys) vk a H 0 π
    let g := frame (Profile.capped sys) vk' a' H' 0 π'
    f.shape = g.shape ∧ f.arities = g.arities ∧ f.points = g.points ∧ f.roots = g.roots ∧
      f.values.size = g.values.size := by
  have fixed := (FixedKey.facts _ _ key).fixed
  have l := recover fixed yes hh hp
  have r := recover fixed yes' hh' hp'
  dsimp only
  rw [l.shape_eq,l.arities_eq,l.points_eq,l.roots_eq,l.length_eq,
    r.shape_eq,r.arities_eq,r.points_eq,r.roots_eq,r.length_eq,stage2,quot,z,ζ]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Cryptix.CertiAkita.V7.RecoverLayout
