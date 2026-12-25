import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybrid

/-!
# Skeletons of programmed runs

Two computations have the same **skeleton** (`Skel R Res c₁ c₂`) when they query at the same
steps, with keys related by `R`, branch alike on every answer, and return results related by
`Res`. Programmed runs of such computations with fresh queries, on the same stream of answers,
consume the same answers at the same positions: their results are related by `Res` and the
entries their logs append are pairwise `R`-related with equal answers (`Skel.progRun`).

## Salted commitments

Two salted commitments of matrices with the same dimensions, on the same salt tape, have the same
skeleton: leaf keys are leaf inputs of the domain on both sides (`LeafRel`), node keys compress
the same digests, and the results are equal (`skel_saltedCommitTO`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Skeletons -/

section Skel

variable (R : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop)

/-- The two computations query at the same steps with `R`-related keys, branch alike on every
answer, and return `Res`-related results. -/
def Skel {α β : Type} (Res : α → β → Prop) : OracleComp ByteAns α → OracleComp ByteAns β → Prop
  | .pure a, .pure b => Res a b
  | .queryBind x k, .queryBind x' k' => R x x' ∧ ∀ y, Skel Res (k y) (k' y)
  | .pure _, .queryBind _ _ => False
  | .queryBind _ _, .pure _ => False

variable {R}

theorem skel_pure {α β : Type} {Res : α → β → Prop} {a : α} {b : β} (h : Res a b) :
    Skel R Res (.pure a) (.pure b) :=
  h

theorem skel_query {x x' : DomainSep.KeyedInput} (h : R x x') :
    Skel R (· = ·) (OracleComp.query (Y := ByteAns) x) (OracleComp.query (Y := ByteAns) x') :=
  ⟨h, fun _ => rfl⟩

theorem Skel.bind {α β γ δ : Type} {Res : α → β → Prop} {Res' : γ → δ → Prop}
    {c₁ : OracleComp ByteAns α} {c₂ : OracleComp ByteAns β} {g₁ : α → OracleComp ByteAns γ}
    {g₂ : β → OracleComp ByteAns δ} (h : Skel R Res c₁ c₂)
    (hg : ∀ a b, Res a b → Skel R Res' (g₁ a) (g₂ b)) : Skel R Res' (c₁.bind g₁) (c₂.bind g₂) := by
  induction c₁ generalizing c₂ with
  | pure a =>
    cases c₂ with
    | pure b => exact hg a b h
    | queryBind _ _ => exact h.elim
  | queryBind x k ih =>
    cases c₂ with
    | pure _ => exact h.elim
    | queryBind x' k' => exact ⟨h.1, fun y => ih y (h.2 y)⟩

theorem Skel.mono {α β : Type} {R' : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop}
    {Res Res' : α → β → Prop} (hR : ∀ x x', R x x' → R' x x')
    (hRes : ∀ a b, Res a b → Res' a b) :
    ∀ {c₁ : OracleComp ByteAns α} {c₂ : OracleComp ByteAns β}, Skel R Res c₁ c₂ →
      Skel R' Res' c₁ c₂
  | .pure a, .pure b, h => hRes a b h
  | .queryBind _ _, .queryBind _ _, h => ⟨hR _ _ h.1, fun y => Skel.mono hR hRes (h.2 y)⟩
  | .pure _, .queryBind _ _, h => h.elim
  | .queryBind _ _, .pure _, h => h.elim

/-- The same computation has its own skeleton, for a reflexive `R`. -/
theorem skel_refl {α : Type} (hR : ∀ x, R x x) :
    ∀ c : OracleComp ByteAns α, Skel R (· = ·) c c
  | .pure _ => rfl
  | .queryBind _ k => ⟨hR _, fun y => skel_refl hR (k y)⟩

/-- **Fresh programmed runs of computations with the same skeleton consume the same answers at
the same positions.** -/
theorem Skel.progRun {α β : Type} {Res : α → β → Prop} :
    ∀ {c₁ : OracleComp ByteAns α} {c₂ : OracleComp ByteAns β}, Skel R Res c₁ c₂ →
      ∀ (l₁ l₂ : Log ByteAns) (ω : List Digest), ProgFresh c₁ l₁ ω → ProgFresh c₂ l₂ ω →
        Res (progRun c₁ l₁ ω).1 (progRun c₂ l₂ ω).1 ∧
          (∃ t₁ t₂, (progRun c₁ l₁ ω).2 = l₁ ++ t₁ ∧ (progRun c₂ l₂ ω).2 = l₂ ++ t₂ ∧
            List.Forall₂ (fun e₁ e₂ : Sigma ByteAns => R e₁.1 e₂.1 ∧ e₁.2 = e₂.2) t₁ t₂) ∧
          progRest c₁ l₁ ω = progRest c₂ l₂ ω
  | .pure a, .pure b, h, l₁, l₂, ω, _, _ =>
    ⟨h, ⟨[], [], (List.append_nil _).symm, (List.append_nil _).symm, .nil⟩, rfl⟩
  | .queryBind x k, .queryBind x' k', h, l₁, l₂, ω, hf₁, hf₂ => by
    rw [progRun_queryBind_fresh' hf₁.1, progRun_queryBind_fresh' hf₂.1,
      progRest_queryBind_fresh hf₁.1, progRest_queryBind_fresh hf₂.1]
    obtain ⟨hr, ⟨t₁, t₂, e₁, e₂, hF⟩, hrest⟩ :=
      Skel.progRun (h.2 (ω.headD default)) _ _ ω.tail hf₁.2 hf₂.2
    refine ⟨hr, ⟨⟨x, ω.headD default⟩ :: t₁, ⟨x', ω.headD default⟩ :: t₂, ?_, ?_,
      .cons ⟨h.1, rfl⟩ hF⟩, hrest⟩
    · rw [e₁, List.append_assoc, List.singleton_append]
    · rw [e₂, List.append_assoc, List.singleton_append]
  | .pure _, .queryBind _ _, h, _, _, _, _, _ => h.elim
  | .queryBind _ _, .pure _, h, _, _, _, _, _ => h.elim

end Skel

/-! ## Salted commitments -/

section Commit

/-- Equal keys, or two leaf inputs of the domain `sep`. -/
def LeafRel (sep : DomainSep) (x x' : DomainSep.KeyedInput) : Prop :=
  x = x' ∨ ∃ p p', x = sep.leafInput p ∧ x' = sep.leafInput p'

theorem leafRel_refl (sep : DomainSep) (x : DomainSep.KeyedInput) : LeafRel sep x x := Or.inl rfl

variable (sep : DomainSep) {R : Type} (enc : Array R → ByteArray)

theorem any_logHeight_eq_of_dims {ms ms' : List (Matrix R)} (hd : dimsOf ms = dimsOf ms')
    (h : ℕ) : (ms.any fun M => M.logHeight = h) = (ms'.any fun M => M.logHeight = h) := by
  have hl : ms.map (fun M => M.logHeight) = ms'.map (fun M => M.logHeight) := by
    have := congrArg (fun a : Array Cryptix.CertiFRI.Dimensions => a.toList.map (·.logHeight)) hd
    simpa [dimsOf, List.map_map, Function.comp_def] using this
  rw [show (ms.any fun M => M.logHeight = h) = ((ms.map fun M => M.logHeight).any (· = h)) by
      simp [List.any_map, Function.comp_def],
    show (ms'.any fun M => M.logHeight = h) = ((ms'.map fun M => M.logHeight).any (· = h)) by
      simp [List.any_map, Function.comp_def], hl]

theorem skel_hashRowsO (row row' : Array R) :
    Skel (LeafRel sep) (· = ·) (hashRowsO sep enc row) (hashRowsO sep enc row') :=
  skel_query (Or.inr ⟨_, _, rfl, rfl⟩)

theorem skel_compressO (a b : Digest) :
    Skel (LeafRel sep) (· = ·) (compressO sep a b) (compressO sep a b) :=
  skel_query (leafRel_refl sep _)

theorem skel_injectAtO {ms ms' : List (Matrix R)} (hd : dimsOf ms = dimsOf ms') (h j : ℕ)
    (d : Digest) :
    Skel (LeafRel sep) (· = ·) (injectAtO sep enc ms h j d) (injectAtO sep enc ms' h j d) := by
  unfold injectAtO
  rw [any_logHeight_eq_of_dims hd h]
  split
  · exact (skel_hashRowsO sep enc _ _).bind fun a b hab => by
      subst hab
      exact skel_compressO sep d a
  · exact skel_pure rfl

/-- **Trees over matrices of the same dimensions have the same skeleton**, with equal results. -/
theorem skel_nodeFromTO {ms ms' : List (Matrix R)} (hd : dimsOf ms = dimsOf ms') :
    ∀ dist h j, Skel (LeafRel sep) (· = ·) (nodeFromTO sep enc ms dist h j)
      (nodeFromTO sep enc ms' dist h j)
  | 0, h, j => (skel_hashRowsO sep enc _ _).bind fun a b hab => by
      subst hab
      exact skel_pure rfl
  | dist + 1, h, j =>
    (skel_nodeFromTO hd dist (h + 1) (2 * j)).bind fun a a' ha => by
      subst ha
      exact (skel_nodeFromTO hd dist (h + 1) (2 * j + 1)).bind fun b b' hb => by
        subst hb
        exact (skel_compressO sep a.1 b.1).bind fun c c' hc => by
          subst hc
          exact (skel_injectAtO sep enc hd h j c).bind fun d d' hd' => by
            subst hd'
            exact skel_pure rfl

theorem dimsOf_saltedMats_eq {T : Type} {ms ms' : List (Matrix T)} (hd : dimsOf ms = dimsOf ms')
    (salt : SaltTape) : dimsOf (saltedMats ms salt) = dimsOf (saltedMats ms' salt) := by
  rw [dimsOf_saltedMats, dimsOf_saltedMats, hd]

/-- **Salted commitments of matrices with the same dimensions on the same tape have the same
skeleton**, with equal results. -/
theorem skel_saltedCommitTO {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    {ms ms' : List (Matrix T)} (hd : dimsOf ms = dimsOf ms') (salt : SaltTape) :
    Skel (LeafRel sep) (· = ·) (saltedCommitTO sep enc ms salt)
      (saltedCommitTO sep enc ms' salt) := by
  have hds := dimsOf_saltedMats_eq hd salt
  unfold saltedCommitTO
  rw [hds]
  exact skel_nodeFromTO sep enc hds _ 0 0

end Commit

end Cryptix.CertiFRI.Zk.WholeProof
