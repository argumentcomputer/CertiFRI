import CryptixProofs.CertiAkita.V7Clean

/-!
# Query support of the pinned batch program

The transcript constructor splits every logical message before issuing
any sponge query. Its digest limit holds on every branch, for all oracle
answers, including early exits and both FRI folding modes. The two
Merkle computations in each shard issue only hash queries.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Support

open Cryptix.CertiFRI Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge)
open scoped Classical

section Programs

variable {X : Type} {Y : X → Type} {α β : Type*}

def Only (p : X → Prop) : OracleComp Y α → Prop
  | .pure _ => True
  | .queryBind x k => p x ∧ ∀ a, Only p (k a)

theorem Only.bind {p : X → Prop} {u : OracleComp Y α} {k : α → OracleComp Y β}
    (first : Only p u) (rest : ∀ a, Only p (k a)) : Only p (u.bind k) := by
  induction u with
  | pure a => exact rest a
  | queryBind q g ih => exact ⟨first.1,fun y => ih y (first.2 y)⟩

theorem Only.mono {p r : X → Prop} {u : OracleComp Y α}
    (h : Only p u) (imply : ∀ q, p q → r q) : Only r u := by
  induction u with
  | pure => trivial
  | queryBind q g ih => exact ⟨imply q h.1,fun a => ih a (h.2 a)⟩

end Programs

variable {F E D K : Type} {nr ns w : ℕ}

abbrev Logical (F E D K : Type) := SpongeQuery (SpongeStarkMsg F E D) D (HashQuery K D)

/-- No more than one digest in either an absorb or a squeeze chunk. -/
def Short : Logical F E D K → Prop
  | .chal _ _ m => (digestsIn m.chunk).length ≤ 1
  | .other _ => True

private theorem tags (cs : List (RawMsg F E D)) :
    (tagSpongeChunks cs).map SpongeStarkMsg.chunk = cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons => exact congrArg (x :: ·) ih

theorem chunk (m : RawMsg F E D) (s : SpongeStarkMsg F E D) (mem : s ∈ splitToSponge m) :
    (digestsIn s.chunk).length ≤ 1 := by
  have h := List.mem_map_of_mem (f := SpongeStarkMsg.chunk) mem
  rw [splitToSponge,tags] at h
  exact digestsIn_mem_splitRawByDigest_le_one m _ h

theorem hash {α : Type*} (c : OracleComp (HashOnlyAnswer K D) α) :
    Only Short (mapHashToSponge c : OracleComp (STAnsSponge F E D K nr ns w) α) := by
  induction c with
  | pure => trivial
  | queryBind q k ih =>
    cases q with
    | chal _ m => exact Empty.elim m
    | other q => exact ⟨trivial,ih⟩

theorem steps (sc : SpongeChain F E D K nr ns w) (cs : List (SpongeStarkMsg F E D))
    (one : ∀ s ∈ cs, (digestsIn s.chunk).length ≤ 1) :
    Only Short (deriveSpongeSteps sc cs) := by
  induction cs generalizing sc with
  | nil => trivial
  | cons c cs ih =>
    rw [deriveSpongeSteps]
    exact ⟨one c List.mem_cons_self,fun _ => ih _ (List.forall_mem_cons.mp one).2⟩

theorem adaptive [Field K] (init : D)
    (next : ∀ i, Transcript (RawMsg F E D) (UTensorChal K nr ns w) i → RawMsg F E D)
    (cap : ℕ → ℕ) (n : ℕ) :
    Only Short (deriveSpongeA init next cap n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [deriveSpongeA]
    apply Only.bind ih
    rintro (_ | ⟨sc,t⟩)
    · trivial
    · dsimp only
      split
      · apply Only.bind (steps sc _ (chunk _))
        intro a
        trivial
      · trivial

section Batch

variable [FieldOps F] [FieldOps E] [TwoAdicOps F] [ExtensionOps F E]
    [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    (init : D) (M : StarkModel F E K) (sys : System F D) (B : Bounds)

attribute [local irreducible] deriveSpongeA mapHashToSponge OracleComp.bind

theorem shard (multi : Bool) (π : Proof F E D (PrunedPaths D) (PrunedPaths D))
    (m pm mid : RawMsg F E D) (pins : Array (Array E)) :
    Only Short (shardCompPinnedSponge (fslots := nr) (slots := ns) (width := w)
      init M sys B multi π m pm mid pins) := by
  cases multi with
  | false =>
    change Only Short (shardCompPinnedBinSponge (fslots := nr) (slots := ns) (width := w)
      init M sys B π m pm mid pins)
    unfold shardCompPinnedBinSponge
    split
    · dsimp only
      apply Only.bind (adaptive ..)
      rintro (_ | ⟨sc,t⟩)
      · trivial
      · apply Only.bind (hash _)
        rintro (_ | ⟨input,commit⟩)
        · trivial
        · exact hash _
    · trivial
  | true =>
    change Only Short (shardCompPinnedMultiSponge (fslots := nr) (slots := ns) (width := w)
      init M sys B π m pm mid pins)
    unfold shardCompPinnedMultiSponge
    by_cases pos : 0 < sys.fri.maxLogArity
    · rw [dite_eq_left pos]
      split
      · dsimp only
        apply Only.bind (adaptive ..)
        rintro (_ | ⟨sc,t⟩)
        · trivial
        · apply Only.bind (hash _)
          rintro (_ | ⟨input,commit⟩)
          · trivial
          · exact hash _
      · trivial
    · rw [dite_eq_right pos]
      trivial

theorem shards (multi : Bool) (m pm : RawMsg F E D) (pins : Array (Array (Array E)))
    (proofs : List (Proof F E D (PrunedPaths D) (PrunedPaths D))) (i : ℕ) :
    Only Short (shardsCompPinnedSponge (fslots := nr) (slots := ns) (width := w)
      init M sys B multi m pm pins proofs i) := by
  induction proofs generalizing i with
  | nil => trivial
  | cons π tail ih =>
    rw [shardsCompPinnedSponge]
    apply Only.bind (shard ..)
    intro result
    exact Only.bind (ih (i+1)) fun _ => trivial

theorem batch (multi : Bool) (a : PAttemptPruned F E D) :
    Only Short (batchComp (fslots := nr) (slots := ns) (width := w)
      init M sys B multi a) :=
  shards init M sys B multi _ _ _ _ _

end Batch

end Cryptix.CertiAkita.V7.Support
