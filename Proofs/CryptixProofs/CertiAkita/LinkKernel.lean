import CryptixProofs.CertiAkita.LinkKernelInitial

/-!
# Exact quadratic history for the parsed link transcript

Every canonical body admits a unique missing linear coefficient.
A successful parse therefore has a final scalar. The endpoint
equality with the value returned by the public kernel remains a
separate check.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_mul scalar_add scalar_nat scalar_zero)
open LinkWire (Transcript Receipt)


def Replay (nv : ℕ) (t : Transcript) (last : F) :=
  ∃ start, scalar start = claim t ∧
    BookSum.Accepted nv 2 start none t.bodies t.point last

variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript} {last : F}

theorem final_iff (h : Receipt nv ctx root air wire t) :
    final? t = some last ↔ Replay nv t last := by
  rw [final?,h.nv_eq,BookSum.replay_iff]
  constructor
  · exact fun ok => ⟨_,initial_receipt h,ok⟩
  · rintro ⟨start,eq,ok⟩
    have same := BookSum.scalar_injective (eq.trans (initial_receipt h).symm)
    exact same ▸ ok

theorem Replay.unique {other : F} (h : Replay nv t last) (g : Replay nv t other) :
    last = other := by
  obtain ⟨x,sx,first⟩ := h
  obtain ⟨y,sy,second⟩ := g
  obtain rfl := BookSum.scalar_injective (sx.trans sy.symm)
  exact first.unique second

theorem quadratic_bodies (h : Receipt nv ctx root air wire t) :
    ∀ b ∈ t.bodies.toList, ∃ c₀ c₂ : F, b = #[c₀,c₂] := by
  intro b mem
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
  obtain ⟨c₀,c₂,_,get,_⟩ := h.round_at ⟨i,hi.trans_eq h.sizes.2.2.2.1⟩
  rw [Array.getElem?_eq_getElem hi] at get
  exact ⟨c₀,c₂,Option.some.inj get⟩

private theorem complete_rounds (bs : List (Array F)) (rs : List F) (start : F)
    (shape : ∀ b ∈ bs, ∃ a c : F, b = #[a,c]) (size : bs.length = rs.length) :
    ∃ y, BookSum.History 2 start (List.replicate bs.length none) bs rs y := by
  induction bs generalizing rs start with
  | nil =>
    cases rs with
    | nil => exact ⟨start,.nil start⟩
    | cons => contradiction
  | cons b bs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨a,c,rfl⟩ := shape b List.mem_cons_self
      let next := BookSum.eval r (BookSum.standard start a [c])
      have step : BookSum.round? 2 start none #[a,c] r = some next := rfl
      obtain ⟨y,tail⟩ := ih rs next (fun x hx => shape x (List.mem_cons_of_mem _ hx))
        (Nat.succ.inj size)
      rw [List.length_cons,List.replicate_succ]
      exact ⟨y,.cons (BookSum.round_iff.mp step) tail⟩

theorem final_exists (h : Receipt nv ctx root air wire t) : ∃ last, final? t = some last := by
  have count : t.bodies.toList.length = nv :=
    Array.length_toList.trans h.sizes.2.2.2.1
  have same : t.bodies.toList.length = t.point.toList.length := by
    rw [count,Array.length_toList,h.sizes.2.2.2.2]
  obtain ⟨y,run⟩ := complete_rounds _ _ (initial t) (quadratic_bodies h) same
  rw [count] at run
  have shape : BookSum.Shape nv 2 none := by
    unfold BookSum.Shape
    rcases h.selected with rfl | rfl <;> decide
  exact ⟨y,(final_iff h).mpr ⟨_,initial_receipt h,shape,h.sizes.2.2.2.1,h.sizes.2.2.2.2,run⟩⟩

theorem check_model (h : Receipt nv ctx root air wire t) (axes : LinkAxis.Axes) (value : F) :
    check t axes value = true ↔
      ∃ last weight, Replay nv t last ∧ weight? t axes = some weight ∧
        scalar last = scalar value * scalar weight := by
  simp only [check_iff,final_iff h,← scalar_mul,BookSum.scalar_injective.eq_iff]

end Cryptix.CertiAkita.LinkKernel
