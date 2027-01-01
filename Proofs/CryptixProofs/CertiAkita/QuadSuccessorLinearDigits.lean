import CryptixProofs.CertiAkita.QuadSuccessorAffine

/-!
# Affine coordinates of the actual expanded witness

The offset in the nibble decoder contributes to the constant term.
The bound on the input array is the padded domain of the new
commitment. No range hypothesis is used in this file.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

def decode (a : Profile) (u : Array F) := unpack a (compact a u)

variable {N d n m w : ℕ}

theorem part_affine (N i : ℕ) : Base N (fun u => scalar (project (part u i))) := by
  simp only [scalar_project,Nibble.project]
  exact ((((Aff.coord N (4*i+0)).add ((Aff.coord N (4*i+1)).scale 16)).add
    ((Aff.coord N (4*i+2)).scale 256)).add ((Aff.coord N (4*i+3)).scale 4096)).add
    (Aff.const _ _ _)

theorem compact_affine (a : Profile) (N i : ℕ) :
    Base N (fun u => scalar ((compact a u).getD i 0)) := by
  by_cases hi : i < active a
  · simp only [compact_at a _ hi]
    by_cases main : i < binaryStart a
    · simp only [ite_eq_left main]
      exact part_affine N i
    · simp only [ite_eq_right main]
      exact Aff.coord ..
  · have empty (u : Array F) : (compact a u).getD i 0 = 0 := by
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by rw [compact_size];omega)]
      rfl
    simp only [empty]
    exact Aff.const ..

def LinearColumns (N : ℕ) (c : Array F → Columns d n) :=
  ∀ j k, Base N (fun u => scalar (c u j k))

structure LinearPath (N : ℕ) (r : Array F → Path w) : Prop where
  main : LinearColumns N (fun u => (r u).main)
  first : LinearColumns N (fun u => (r u).first)
  second : LinearColumns N (fun u => (r u).second)

theorem loaded (a : Profile) (i : ℕ) :
    LinearColumns (d:=d) (n:=n) N (fun u => load (compact a u) i) :=
  fun j k => compact_affine a N (i+j.val*d+k.val)

attribute [local irreducible] load compact

theorem source (a : Profile) (N : ℕ) :
    LinearPath N (fun u => (decode a u).source) := by
  simp only [decode,unpack]
  exact ⟨loaded a (tStart a),loaded a (binaryStart a),loaded a (binaryStart a+1024*32+1024*32)⟩

theorem opening (a : Profile) (N : ℕ) :
    LinearPath N (fun u => (decode a u).opening) := by
  simp only [decode,unpack]
  exact ⟨loaded a (eStart a),loaded a (binaryStart a+1024*32),
    loaded a (binaryStart a+1024*32+1024*32+256*16)⟩

theorem bits (shape : n*d = 128*m) {c : Array F → Columns d n} (h : LinearColumns N c)
    (j : Fin m) : Base N (fun u => decodeBits shape (c u) j) := by
  unfold decodeBits
  exact Aff.sum _ (fun _ => (h _ _).scale _)

theorem action (M : RingMatrix p d 1 n) {c : Array F → Columns d n} (h : LinearColumns N c)
    (k : Fin d) : Base N (fun u => scalar (Poly.action M (c u) 0 k)) := by
  simp only [QuadMatrixCommit.action_field]
  apply Aff.sum
  intro j
  exact Aff.convolve_left _ _ (h j) _

theorem inner {r : Array F → Path w} (h : LinearPath N r)
    (j : Fin w) (k : Fin 256) : Base N (fun u => decode8 (r u) j k) := by
  unfold decode8
  exact Aff.sum _ (fun _ => (h.main _ _).scale _)

theorem response (a : Profile) (N : ℕ) (j : Fin (8*a.width)) (k : Fin 1024) :
    Base N (fun u => decodeZ (a:=a) (decode a u).response j k) := by
  simp only [decodeZ,sum3,decode,unpack]
  exact Aff.sum _ (fun i => (loaded (d:=1024) (N:=N) a 0 (limb j i) k).scale _)

theorem decodedT (a : Profile) (N : ℕ) (j : Fin a.width) (k : Fin 1024) :
    Base N (fun u => decodeT a (decode a u).source j k) :=
  inner (source a N) _ _

theorem decodedE (a : Profile) (N : ℕ) (j : Fin a.width) (k : Fin 256) :
    Ext N (fun u => decodeE a (decode a u).opening j k) := by
  unfold decodeE
  exact Aff.sum _ (fun _ => (Aff.embed (inner (opening a N) _ _)).scale _)

theorem lane (a : Profile) (N : ℕ) (i : Fin (2^dimension a)) (j : Fin 5) :
    Base N (fun u => RangeSum.lanes a u i j) := by
  by_cases live : i.val < binaryStart a
  · cases j using Fin.cases with
    | zero =>
      simp only [RangeSum.lanes,dite_eq_left live,Fin.cases_zero]
      exact Aff.const ..
    | succ j =>
      simp only [RangeSum.lanes,dite_eq_left live,Fin.cases_succ]
      exact Aff.coord ..
  · cases j using Fin.cases with
    | zero =>
      simp only [RangeSum.lanes,dite_eq_right live,Fin.cases_zero]
      exact compact_affine a N _
    | succ j =>
      simp only [RangeSum.lanes,dite_eq_right live,Fin.cases_succ]
      exact Aff.const ..

theorem terminal (a : Profile) (N : ℕ) (pt : List L) (j : Fin 5) :
    Ext N (fun u => Nibble.value (RangeSum.lanes a u) j pt) := by
  unfold Nibble.value
  exact Aff.sum _ (fun i => (Aff.embed (lane a N i j)).scale _)

end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
