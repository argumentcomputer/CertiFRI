import CryptixProofs.CertiAkita.WeightedEntryStable
import CryptixProofs.CertiAkita.WeightedStepsStable

/-!
# Database stability of the eight weighted terminal predicates

Terminal messages use only a predecessor state and a single digest for
the coefficient pair. A seed stable under the enlarged WHIR reference
set therefore gives a stable test for all eight absorptions.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Terminal

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Execution

variable {start : Seed} {D : Table} {x : WhirQromX} {y : WhirQromY}

theorem classify (hit : mark start D x y) :
    ∃ r s b, absorbKeyInfoOfOpt (some x) = some (r,s,b) ∧ 32 ≤ r.toNat ∧ r.toNat < 40 := by
  obtain ⟨t,read,_⟩ := hit
  unfold target at read
  obtain ⟨_,get,_⟩ := Option.bind_eq_some_iff.mp read
  unfold decodeKey at get
  obtain ⟨⟨r,s,b⟩,info,get⟩ := Option.bind_eq_some_iff.mp get
  dsimp only at get
  split at get
  · next ok => exact ⟨r,s,b,info,ok⟩
  · cases get

theorem rate259 (start : Seed) (D : Table) (x : WhirQromX) :
    FractionLE (mark start D x) (((3:ℝ)/4)/2^259) := by
  apply (mark_rate start D x).mono_right
  rw [show (2:ℝ)^318 = 2^59 * 2^259 by rw [←pow_add],←div_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem Hit.stored {point targets : Array EF} {em : ExtraMaskOpening}
    {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64}
    {ρ γ β ξ : EF} {oods : Array (EF × EF)}
    {f : M22 D point targets em c t claim root ρ γ β ξ oods} {k : TerminalKeys f}
    (hit : Hit start k) :
    ∃ x y, D x = some y ∧ mark start D x y := by
  obtain ⟨j,m,y,_,key,bad⟩ := hit
  exact ⟨_,y,key,bad⟩

attribute [local irreducible] dbAbsorbInfo dbPreimageSc decodeDigest64 xofScanExt5

private theorem no_step {A B : Type} (f g : A → Option B) :
    (none >>= f) = (none >>= g) :=
  (show (none >>= f) = none from rfl).trans (show none = (none >>= g) from rfl)

private theorem message_eq {u : WhirQromY} {b : ByteArray}
    (nc : ¬DbHasCollision whirObs D) (free : D x = none)
    (safe : ∀ d, decodeDigest64 b = some d → u 0 ≠ d) :
    Steps.message (Function.update D x (some u)) b = Steps.message D b := by
  unfold Steps.message
  cases h : decodeDigest64 b with
  | none => rw [Option.bind_none,Option.bind_none]
  | some d => rw [Option.bind_some,Option.bind_some,dbPreimageSc_update_of_ne nc free (safe d h)]

attribute [local irreducible] Steps.message

theorem read_stable (h : Entry.Steady start) : ∀ j, Entry.Steady (read start · j ·) := by
  intro j
  induction j with
  | zero =>
    intro D x u s nc free fresh ne
    dsimp only
    rw [read,read]
    exact h D x u s nc free fresh ne
  | succ j ih =>
    intro D x u s nc free fresh ne
    dsimp only
    rw [read,read]
    split
    · rw [dbAbsorbInfo_update_of_ne nc free ne]
      cases old : dbAbsorbInfo D s with
      | none => exact no_step ..
      | some info =>
        obtain ⟨r,p,b,y⟩ := info
        have prior := dbAbsorbInfo_mem_mentioned old
        have msg := message_eq (u := u) nc free (b := b) fun d hd => Entry.different fresh (prior.2.1 d hd)
        have same : read start (Function.update D x (some u)) j p = read start D j p :=
          ih D x u p nc free fresh (Entry.different fresh prior.1)
        rw [Steps.some_do,Steps.some_do]
        dsimp only
        simp only [same,msg]
    · rfl

theorem target_stable (h : Entry.Steady start) {u : WhirQromY} {key : WhirQromX}
    (nc : ¬DbHasCollision whirObs D) (free : D x = none)
    (fresh : u 0 ∉ touched D) (safe : u 0 ∉ keyRefDigests key) :
    target start (Function.update D x (some u)) key = target start D key := by
  unfold target
  cases eq : decodeKey key with
  | none => exact no_step ..
  | some p =>
    unfold decodeKey at eq
    obtain ⟨⟨r,s,b⟩,raw,eq⟩ := Option.bind_eq_some_iff.mp eq
    have prior := Steps.key_prior raw
    dsimp only at eq
    split at eq
    · next role =>
      cases eq
      have msg := message_eq (u := u) nc free (b := b) fun d hd e => safe (e ▸ prior.2 d hd)
      have same : read start (Function.update D x (some u)) (r.toNat-32) s =
          read start D (r.toNat-32) s :=
        read_stable h _ D x u s nc free fresh (fun e => safe (e ▸ prior.1))
      rw [Steps.some_do,Steps.some_do]
      dsimp only
      simp only [same,msg]
    · cases eq

theorem stable (h : Entry.Steady start) : Stable (mark start) := by
  intro D x u nc free fresh k y safe
  have safe' : u 0 ∉ keyRefDigests k := fun m => safe (Finset.mem_union_right _ m)
  unfold mark
  rw [target_stable h nc free fresh safe']

theorem stable_terminal (seed : Entry.Seed) (law : Entry.Lawful seed) :
    Stable (mark (Entry.terminal seed)) :=
  stable (Entry.terminal_stable seed law)

end Cryptix.CertiAkita.BlindedHop.Weighted.Terminal
