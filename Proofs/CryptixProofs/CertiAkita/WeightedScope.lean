import CryptixProofs.CertiAkita.WeightedQueryAdvance

/-!
# Stability when the WHIR initialization determines the scope

A setup key can use its own predecessor. Every later query reaches
that predecessor through a recorded absorption. The distribution of the
current answer is therefore tested using a scope read from the same
database, provided the scope itself is stable at a protected digest.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Source

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom

attribute [local irreducible] dbAbsorbInfo dbPreimageExt5 dbPreimageRes dbPowInfo
  absorbKeyInfoOfOpt Pending.read fromDb scanFive xofScanExt5

abbrev Reader := Table → Scope

def Steady (f : Reader) :=
  ∀ (D : Table) (x : WhirQromX) (u : WhirQromY) (s : Digest64),
    ¬DbHasCollision whirObs D → D x = none → u 0 ∉ touched D → u 0 ≠ s →
    f (Function.update D x (some u)) s = f D s

def seed (f : Reader) : Entry.Seed := fun D => Query.seed (f D) D

variable {σ τ : Scope} {D : Table}

theorem first {s : Digest64} (eq : σ s = τ s) (b : ByteArray) :
    readFirst σ D s b = readFirst τ D s b := by
  simp only [readFirst,eq]

def Agree (σ τ : Scope) (D : Table) := ∀ s ∈ dbMentionedDigests D, σ s = τ s

variable (eq : Agree σ τ D)
include eq

theorem second (s : Digest64) (b : ByteArray) : readSecond σ D s b = readSecond τ D s b := by
  unfold readSecond
  apply Option.bind_congr
  rintro ⟨r,t,c,y⟩ h
  simp only [first (eq t (dbAbsorbInfo_mem_mentioned h).1)]

attribute [local irreducible] readSecond

theorem setup (k : WhirQromX) (y : WhirQromY)
    (key : ∀ s ∈ keyRefDigests k, σ s = τ s) :
    mark σ D k y ↔ mark τ D k y := by
  unfold mark
  cases h : absorbKeyInfoOfOpt (some k) with
  | none => rfl
  | some t =>
    obtain ⟨r,s,b⟩ := t
    simp only [first (key s (Steps.key_prior h).1),second eq]

theorem start (s : Digest64) : Steps.readStart σ D s = Steps.readStart τ D s := by
  simp only [Steps.readStart,second eq]

theorem steps (j : ℕ) (s : Digest64) (b : ByteArray) :
    Steps.readAux σ D j s b = Steps.readAux τ D j s b := by
  induction j generalizing s b with
  | zero => simp only [Steps.readAux,start eq]
  | succ j ih => simp only [Steps.readAux,ih]

theorem current (k : WhirQromX) : Steps.current σ D k = Steps.current τ D k := by
  simp only [Steps.current,Steps.readStep,steps eq]

theorem early (k : WhirQromX) (y : WhirQromY)
    (key : ∀ s ∈ keyRefDigests k, σ s = τ s) :
    FoldMarker.joint σ D k y ↔ FoldMarker.joint τ D k y := by
  simp only [FoldMarker.joint,FoldMarker.extra,Steps.joint,Steps.marked,current eq,setup eq k y key]

theorem shift (s : Digest64) : Query.readShift σ D s = Query.readShift τ D s := by
  simp only [Query.readShift,Query.readRoot,Query.readThird,steps eq]

theorem query (k : WhirQromX) (y : WhirQromY)
    (key : ∀ s ∈ keyRefDigests k, σ s = τ s) :
    Query.joint σ D k y ↔ Query.joint τ D k y := by
  unfold Query.joint
  cases Query.branch k with
  | prior => exact early eq k y key
  | ood => rfl
  | work => simp only [shift eq]

theorem entry (s : Digest64) : Query.seed σ D s = Query.seed τ D s := by
  simp only [Query.seed,shift eq]

omit eq
variable {f : Reader}

theorem agree (law : Steady f) {x : WhirQromX} {u : WhirQromY}
    (nc : ¬DbHasCollision whirObs D) (free : D x = none) (fresh : u 0 ∉ touched D) :
    Agree (f (Function.update D x (some u))) (f D) D := by
  intro s h
  exact law D x u s nc free fresh (fun e => fresh_old fresh (mem_dbTouched_of_mentioned (e ▸ h)))

theorem stable (law : Steady f) : Stable (fun D => Query.joint (f D) D) := by
  intro D x u nc free fresh k y safe
  let before := f (Function.update D x (some u))
  exact (Query.stable_joint before D x u nc free fresh k y safe).trans
    (query (agree law nc free fresh) k y fun s h =>
      law D x u s nc free fresh (fun e => safe (Finset.mem_union_right _ (e ▸ h))))

theorem lawful (law : Steady f) : Entry.Lawful (seed f) := by
  refine ⟨fun D s e => Query.seed_root (f D) D s e,?_⟩
  intro D x u s nc free fresh ne
  exact (Query.seed_stable _ D x u s nc free fresh ne).trans
    (entry (agree law nc free fresh) s)

end Cryptix.CertiAkita.BlindedHop.Weighted.Source
