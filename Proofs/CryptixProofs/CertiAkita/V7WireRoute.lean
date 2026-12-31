import CryptixProofs.CertiAkita.V7WireSpace

/-!
# Share all real Merkle and APQ2 byte labels in the bounded sponge game

A lookup of the digest lane of a Merkle query is the actual
personalized row or parent message. The APQ2 side uses the whole
statement and the actual serialized address. All challenge lanes,
and any unused components of Merkle answers, stay in a separate
typed register. This routing is injective even on adversarial queries.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

variable (sys : System5) (b : BatchBounds)

def select : Combined.Domain sys b → Option Key
  | .inl a => some (.inl a)
  | .inr (⟨.other q,_⟩,j) => if j = 0 then some (.inr (.inl q)) else none
  | .inr (⟨.chal ..,_⟩,_) => none

theorem outer_iff (x : Combined.Domain sys b) (a : Public.Domain) :
    select sys b x = some (.inl a) ↔ x = .inl a := by
  rcases x with y | ⟨⟨q,h⟩,j⟩
  · simp [select]
  · cases q <;> simp only [select,reduceCtorEq]
    split <;> simp

theorem tree_iff (x : Combined.Domain sys b) (q : Merkle.Query) :
    select sys b x = some (.inr (.inl q)) ↔
      ∃ h, x = .inr (⟨.other q,h⟩,0) := by
  rcases x with y | ⟨⟨k,h⟩,j⟩
  · simp [select]
  · cases k with
    | chal i d m => simp [select,Subtype.ext_iff]
    | other r =>
      constructor
      · rw [select]
        split
        · next hzero =>
          intro eq
          cases eq
          exact ⟨h,by rw [hzero]⟩
        · simp
      · rintro ⟨hr,e⟩
        rw [e,select,ite_eq_left rfl]

theorem no_transcript (x : Combined.Domain sys b) (k : Physical.Key) :
    select sys b x ≠ some (.inr (.inr k)) := by
  rcases x with y | ⟨⟨q,h⟩,j⟩
  · simp [select]
  · cases q <;> simp only [select,ne_eq,reduceCtorEq,not_false_eq_true]
    split <;> simp

theorem unique {x y : Combined.Domain sys b} {k : Key}
    (a : select sys b x = some k) (c : select sys b y = some k) : x = y := by
  rcases k with u | q | t
  · exact ((outer_iff ..).mp a).trans ((outer_iff ..).mp c).symm
  · obtain ⟨_,rfl⟩ := (tree_iff ..).mp a
    obtain ⟨_,rfl⟩ := (tree_iff ..).mp c
    rfl
  · exact False.elim (no_transcript sys b _ _ a)

variable (extra : ℕ)

abbrev PhysicalBox := Box (limit (Profile.capped sys) extra)

abbrev Space := PhysicalBox sys extra ⊕ Combined.Domain sys b

theorem fits {x : Combined.Domain sys b} {k : Key} (h : select sys b x = some k) :
    (label k).2.size ≤ limit (Profile.capped sys) extra := by
  rcases k with a | q | t
  · exact outer_size _ _ a
  · obtain ⟨entry,_⟩ := (tree_iff ..).mp h
    apply tree_size
    cases q <;> exact entry
  · exact False.elim (no_transcript sys b _ _ h)

def route (x : Combined.Domain sys b) : Space sys b extra :=
  match h : select sys b x with
  | none => .inr x
  | some k => .inl ⟨label k,fits sys b extra h⟩

theorem route_injective : Function.Injective (route sys b extra) := by
  intro x y eq
  unfold route at eq
  split at eq <;> split at eq
  · exact Sum.inr.inj eq
  · contradiction
  · contradiction
  · next a ha c hc =>
    have same : a = c := injective (congrArg Subtype.val (Sum.inl.inj eq))
    exact unique sys b ha (hc.trans (congrArg some same.symm))

def embedding : Combined.Domain sys b ↪ Space sys b extra :=
  ⟨route sys b extra,route_injective sys b extra⟩

theorem on_public (x : Public.Domain) :
    embedding sys b extra (.inl x) =
      .inl (outer (Profile.capped sys) extra x) := rfl

theorem on_challenge (i : ℕ) (d : Digest64) (m : SpongeStarkMsg Goldilocks GoldilocksExt5 Digest64) (h)
    (j : Fin (Pool.length (Profile.capped sys).fri)) :
    embedding sys b extra (.inr (⟨.chal i d m,h⟩,j)) =
      .inr (.inr (⟨.chal i d m,h⟩,j)) := rfl

end Cryptix.CertiAkita.V7.WireHash
