import CryptixProofs.CertiAkita.QuadSuccessorRadixImages

/-!
# Binding one recursive payload to all of the range auxiliaries

This alternative uses the accepted alphabet at each row. The
difference radius is 15 at A and B and 1 at each compression
matrix. This deterministic statement makes no hardness claim.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

variable {a : Profile} {s u v : Array F} {n : ℕ} {cm : Row}

def path (s v : Array F) (n : ℕ) : Path (16*n) :=
  let r := outer s v n
  ⟨planes v n,QuadCompress.digits 32 1024 r,
    QuadCompress.digits 16 256 (QuadCompress.first s r)⟩

theorem path_ranged (s v : Array F) (n : ℕ) : (path s v n).Ranged := by
  constructor
  · intro j k
    have h := small_bound (planes_small v n j k)
    exact (balanced_iff _).mpr (by change -32768 ≤ (scalar (planes v n j k)).valMinAbs ∧
        (scalar (planes v n j k)).valMinAbs ≤ 32767;omega)
  · exact fun j k => (negativeBit_iff _).mpr (QuadCompress.digits_mem _ j k)
  · exact fun j k => (negativeBit_iff _).mpr (QuadCompress.digits_mem _ j k)

theorem path_equations (s v : Array F) (n : ℕ) :
    (path s v n).Equations s (QuadCompress.compress s (outer s v n)) := by
  simp only [path]
  constructor
  · intro j
    rw [← Poly.Packed.row_correct]
    exact QuadCompress.digits_recompose (by decide : 1024*32 = 128*256) _ j
  · intro j
    rw [← QuadCompress.row_action s 1024 (outer s v n) j]
    exact QuadCompress.digits_recompose (by decide : 256*16 = 128*32) _ j
  · intro j
    exact (QuadCompress.row_action s 256 (QuadCompress.first s (outer s v n)) j).symm

def PathConflict (s u v : Array F) (n : ℕ) :=
  let x := path s u n
  let y := path s v n
  RowConflict (QuadMatrixCommit.matrix s 256 (16*n)) x.main y.main 15 ∨
    RowConflict (QuadCompress.matrix s 32 1024) x.first y.first 1 ∨
    RowConflict (QuadCompress.matrix s 16 256) x.second y.second 1

theorem path_cases (hu : QuadCompress.compress s (outer s u n) = cm)
    (hv : QuadCompress.compress s (outer s v n) = cm) :
    planes u n = planes v n ∨ PathConflict s u v n := by
  have eu := path_equations s u n
  have ev := path_equations s v n
  rw [hu] at eu
  rw [hv] at ev
  rcases Path.binding (path_ranged ..) (path_ranged ..) eu ev with eq|hit|bits
  · exact .inl (congrArg Path.main eq)
  · exact .inr (.inl ⟨hit.different,hit.same,
      small_difference (planes_small u n) (planes_small v n)⟩)
  · exact .inr (.inr bits)

def Disagreement (s : Array F) (a : Profile) (u v : Array F) :=
  (∃ b, RowConflict (matrix s) (block a u b) (block a v b) 15) ∨
    PathConflict s (images s a u) (images s a v) (blocks a)

theorem commit_iff :
    commit? s a u = some cm ↔
      s.size = a.capacity ∧ valid a u = true ∧ commit s a u = cm := by
  simp [commit?,and_assoc]

theorem binding (hu : commit? s a u = some cm) (hv : commit? s a v = some cm) :
    u = v ∨ Disagreement s a u v := by
  obtain ⟨_,ru,pu⟩ := commit_iff.mp hu
  obtain ⟨_,rv,pv⟩ := commit_iff.mp hv
  unfold commit at pu pv
  rcases path_cases pu pv with same|hit
  · by_cases eq : ∀ b, block a u b = block a v b
    · exact .inl (block_injective ru rv eq)
    · obtain ⟨b,ne⟩ := not_forall.mp eq
      have left : Each small (block a u b) := fun _ _ => valid_at ru _
      have right : Each small (block a v b) := fun _ _ => valid_at rv _
      exact .inr (.inl ⟨b,ne,inner_eq same b,small_difference left right⟩)
  · exact .inr (.inr hit)

theorem binding_bytes {x y : Row} (hu : commit? s a u = some x) (hv : commit? s a v = some y)
    (same : QuadProduct.encodeRow x = QuadProduct.encodeRow y) :
    u = v ∨ Disagreement s a u v := by
  cases QuadMatrixCommit.encodeRow_injective same
  exact binding hu hv

theorem honest {A : Cryptix.CertiWHIR.WhirHashOracle} {pub : WideAir.Public}
    {b : Packet} {H : LinkPath.Hash} {out : QuadFold.Issue} {k : Key} {ax : LinkAxis.Axes}
    {cells : Array F} (r : QuadFold.Run A pub b H out k ax) (data : QuadFold.SourceData s cells k out) :
    let v := pack (QuadSuccessor.honest s cells k.profile out H)
    let x := expand k.profile v
    commit? s k.profile x = some (commit s k.profile x) ∧ compact k.profile x = v ∧
    Nibble.Clear (errors k.profile x) ∧ Equations s k out H (unpack k.profile (compact k.profile x)) := by
  obtain ⟨setup,w,h,eq⟩ := complete r data
  have ok := valid_expand h
  refine ⟨commit_iff.mpr ⟨setup.size,ok,rfl⟩,compact_expand h,((valid_clear ..).mp ok).2,?_⟩
  rw [compact_expand h,((read_iff ..).mp h).1,unpack_pack]
  exact eq

end Cryptix.CertiAkita.QuadSuccessor.Radix16
