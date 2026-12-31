import Cryptix.CertiAkita.ParamCertData

/-!
# Separating the compact fold from the shallow shell plan

A paired response draws its own 128-bit word at each block. Pairing
two responses does not change the support of an individual slot.
The shallow plans require a signed unit shell at each nonterminal
and one more at the terminal. This check concerns that geometry and
its framing only.
-/

namespace Cryptix.CertiAkita.ParamCert

open Cryptix.CertiBlake2b Fp128 OuterAir
open Fp128.CommitBinding (Stage)

open Fp128.UnitShell

def Draw.capacity (d : Draw) : Nat :=
  2^(d.units+d.doubles) * (Sparse.choose d.dimension d.units *
    Sparse.choose (d.dimension-d.units) d.doubles)

def Draw.Tight (d : Draw) : Prop :=
  2^d.bits ≤ d.capacity ∧ d.capacity < 2^(d.bits+1)

def sparse : Draw := ⟨64,31,10,128⟩

attribute [local irreducible] Sparse.choose

theorem reference_draw :
    reference.folding.nonterminal = [sparse] ∧
    reference.folding.terminal = none ∧ sparse.Tight :=
  ⟨rfl,rfl,Sparse.slot_width⟩

def shell (p : Profile) : Draw := ⟨p.d,p.w,0,p.k⟩

theorem shell_tight (p : Profile) : (shell p).Tight := by
  simp only [Draw.Tight,Draw.capacity,shell,Sparse.choose_zero,Nat.mul_one,Nat.add_zero]
  exact p.bounds

theorem shell_width (p : Profile) :
    256 ≤ (shell p).dimension ∧ 265 ≤ (shell p).bits ∧ (shell p).bits ≤ 512 ∧
    (shell p).doubles = 0 := by
  exact ⟨by cases p <;> decide,p.min_bits,by cases p <;> decide,rfl⟩

theorem profile_table :
    [Profile.d256,.d512,.d1024,.d2048].map shell =
      [⟨256,64,0,267⟩,⟨512,46,0,265⟩,⟨1024,38,0,268⟩,⟨2048,32,0,265⟩] := rfl

theorem sparse_short (p : Profile) :
    sparse.dimension < (shell p).dimension ∧ sparse.capacity < 2^(shell p).bits := by
  have shape := shell_width p
  refine ⟨Nat.lt_of_lt_of_le (by decide) shape.1,Nat.lt_of_lt_of_le reference_draw.2.2.2 ?_⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) shape.2.1)

def slots (c : Certificate) :=
  c.folding.nonterminal ++ c.folding.terminal.toList

/-- Structural prerequisites for using the existing shallow framing.
The checker does not infer a matrix theorem, an admissible traffic
budget or a verifier implementation from these parameters. -/
def matchesPlan (c : Certificate) (p : Shallow.Plan) : Bool :=
  decide (c.shape.modulus = q ∧ c.shape.extension = 2 ∧ c.shape.nonresidue = 7 ∧
    c.folding.nonterminal.length = p.depth ∧ c.folding.terminal.isSome = true ∧
    slots c = p.levels.map shell ∧ Shallow.personal ∈ c.transcript.domains ∧
    c.wire.exclusiveCap ≤ 100000)

theorem matches_iff (c : Certificate) (p : Shallow.Plan) :
    matchesPlan c p = true ↔
      c.shape.modulus = q ∧ c.shape.extension = 2 ∧ c.shape.nonresidue = 7 ∧
      c.folding.nonterminal.length = p.depth ∧ c.folding.terminal.isSome = true ∧
      slots c = p.levels.map shell ∧ Shallow.personal ∈ c.transcript.domains ∧
      c.wire.exclusiveCap ≤ 100000 := by
  rw [matchesPlan,decide_eq_true_eq]

theorem matched_slots {c : Certificate} {p : Shallow.Plan} (valid : matchesPlan c p = true) :
    (c.folding.nonterminal.length = 1 ∨ c.folding.nonterminal.length = 2) ∧
    ∀ d ∈ slots c, d.Tight ∧ 256 ≤ d.dimension ∧ 265 ≤ d.bits ∧ d.bits ≤ 512 ∧
      d.doubles = 0 := by
  obtain ⟨_,_,_,depth,_,all,_⟩ := (matches_iff c p).mp valid
  rw [depth,all]
  refine ⟨p.shallow,fun d member => ?_⟩
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
  exact ⟨shell_tight a,shell_width a⟩

theorem reference_not_plan (p : Shallow.Plan) : matchesPlan reference p = false := by
  cases h : matchesPlan reference p with
  | false => rfl
  | true =>
    have small : 265 ≤ sparse.bits := ((matched_slots h).2 sparse (by exact List.Mem.head _)).2.2.1
    exact False.elim ((by decide : ¬265 ≤ sparse.bits) small)

theorem disjoint {c : Certificate} (checked : check c = true) (p : Shallow.Plan) :
    matchesPlan c p = false := by
  rw [(check_iff c).mp checked]
  exact reference_not_plan p

theorem framed_draw (p : Shallow.Plan) (k : Shallow.Key p) :
    let d := shell (Shallow.profile p k)
    d.Tight ∧ UnitShell.Valid d.units (Shallow.challenge p k) ∧
      UnitShell.encode d.units (Shallow.challenge p k) =
        (UnitShell.slot (Shallow.profile p k) (Shallow.blake p k)).val :=
  ⟨shell_tight _,Shallow.challenge_valid p k,UnitShell.encode_draw _ _⟩

end Cryptix.CertiAkita.ParamCert
