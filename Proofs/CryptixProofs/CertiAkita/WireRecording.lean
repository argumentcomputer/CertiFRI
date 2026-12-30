import CryptixProofs.CertiAkita.OracleReplayRecorded
import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Standard-QRO acceptance of the noninteractive Akita reference verifier

A measured prover output determines the entire public input and candidate
frame. If the classical verifier accepts, every completion of its recorded
database gives the same verdict for the same bytes. The compressed-game
probability remains an explicit term in the theorem.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle OracleReplay
open scoped Classical

structure Frame (q : ℕ) where
  commitment : R q
  point : Point q
  value : Fin q
  bytes : ByteArray

variable {q : ℕ} [NeZero q] {σ X Y W : Type}
  (p : Params q) (d : Plan q σ X Y) (frame : W → Frame q)

def accepts (w : W) (H : X → Y) : Prop :=
  let f := frame w
  Wire.verifyOpeningBytes p (d.oracle H) f.commitment f.point f.value f.bytes = true

/-- The verifier's run, including rejection of malformed byte encodings. -/
def program (y₀ : Y) (w : W) : Comp X Y Bool :=
  let f := frame w
  verify p d y₀ f.commitment f.point f.value f.bytes

/-- The event only uses facts about the measured output and its
recorded database. Unrecorded answers can be filled arbitrarily. -/
def allCompletions (bad : W → Prop) (w : W) (D : X → Option Y) : Prop :=
  bad w ∧ ∀ H : X → Y, (∀ x y, D x = some y → H x = y) → accepts p d frame w H

private def history (x₀ : X) (y₀ : Y) (bad : W → Prop) (s : VerState X Y W (budget p)) : Prop :=
  ∃ H, (bad (verSavedAdv s).2.2 ∧ accepts p d frame (verSavedAdv s).2.2 H) ∧
    (∀ i, verTrX s i = nextQueryAt (trYFun y₀ (verTrY s)) i.val
      (program p d frame y₀ (verSavedAdv s).2.2)) ∧
    (∀ i, verTrY s i = H ((verTrX s i).getD x₀))

private theorem history_sufficient (x₀ : X) (y₀ : Y) (bad : W → Prop)
    (z : COState (VerState X Y W (budget p)) X Y) :
    (history p d frame x₀ y₀ bad z.1 ∧ ∀ i x, verTrX z.1 i = some x →
      z.2 x = some (verTrY z.1 i)) →
    allCompletions p d frame bad (verSavedAdv z.1).2.2 z.2 := by
  rcases z with ⟨s,D⟩
  rintro ⟨⟨H, ⟨badw, ok⟩, hx, hy⟩, recorded⟩
  refine ⟨badw, ?_⟩
  intro G hG
  let ans := trYFun y₀ (verTrY s)
  let f := frame (verSavedAdv s).2.2
  have agree : ∀ k < budget p, ∀ x,
      nextQueryAt ans k (verify p d y₀ f.commitment f.point f.value f.bytes) = some x →
      ans k = H x ∧ D x = some (ans k) := by
    intro k hk x h
    have heq : verTrX s ⟨k,hk⟩ = some x := (hx _).trans h
    have ha : ans k = verTrY s ⟨k,hk⟩ := dite_eq_left hk
    rw [ha]
    exact ⟨by simpa only [heq, Option.getD_some] using hy ⟨k,hk⟩,
      recorded ⟨k,hk⟩ x heq⟩
  have same := verdict_of_recording p d f.commitment f.point f.value y₀ f.bytes H ans D
    (fun k hk x h => (agree k hk x h).1) (fun k hk x h => (agree k hk x h).2) G hG
  exact same.trans ok

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype W] (A : Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)

def recordedProbability (Q : ℕ) (bad : W → Prop) : ℝ :=
  let comp := fun a : X × (Y × W) => program p d frame y₀ a.2.2
  let alg := verCOAlg comp op x₀ y₀ A.unitary A.norm (Q+1) (budget p)
  measProb (fun s => allCompletions p d frame bad (verSavedAdv s.1).2.2 s.2)
    (liftAdv (verFinalOfComp x₀ (budget p)) (runAlg alg (Q+1+budget p)))

/-- The event `bad` can include a predicate on the application statement,
or restrictions on the proof. It cannot depend on a fresh oracle completion. -/
theorem wire_recording (hop : ∀ u, op u y₀ = u) (Q : ℕ) (bad : W → Prop) :
    probability A op Q (fun w H => bad w ∧ accepts p d frame w H) ≤
      recordedProbability p d frame A op x₀ y₀ Q bad +
        2 * (budget p : ℝ) / Fintype.card Y := by
  let comp := fun a : X × (Y × W) => program p d frame y₀ a.2.2
  let P := fun (a : X × (Y × W)) (H : X → Y) =>
    bad a.2.2 ∧ accepts p d frame a.2.2 H
  have he : ∀ a H, P a H →
      history p d frame x₀ y₀ bad (verFullPerm comp op x₀ y₀ (budget p) H
        (a.1, (a.2.1, (a.2.2, verRegInit x₀ y₀ (budget p))))) := by
    intro a H h
    obtain ⟨saved, hx, hy⟩ := verFullPerm_spec comp op x₀ y₀ hop (budget p) H a
    unfold history
    rw [saved]
    exact ⟨H,h,hx,hy⟩
  rw [extra_query]
  have recBound := @stdQro_classicalVerifier_recording_bound X Y W Bool _ _ _ _ _ _
    comp op x₀ y₀ hop A.step A.unitary A.init A.norm (Q+1) (budget p) P
    (fun H a => Classical.propDecidable (P a H)) (history p d frame x₀ y₀ bad) _ he
  have hm := measProb_mono (history_sufficient p d frame x₀ y₀ bad)
    (liftAdv (verFinalOfComp x₀ (budget p))
      (runAlg (verCOAlg comp op x₀ y₀ A.unitary A.norm (Q+1) (budget p)) (Q+1+budget p)))
  exact recBound.trans (add_le_add hm le_rfl)

/-- A verified frame whose actual transcript includes a marked query. -/
def markedFrame (mark : X → Y → Prop) (w : W) (H : X → Y) : Prop :=
  let f := frame w
  accepts p d frame w H ∧ ∃ a,
    Wire.encodeOpening p (d.oracle H) a = some f.bytes ∧
    ∃ x ∈ keys d f.commitment f.point f.value a H, mark x (H x)

include x₀ y₀ in
/-- Bind the probability estimate to the verifier's actual decoded opening.
Every retry nonce is part of the recorded final query. -/
theorem wire_marked (hop : ∀ u, op u y₀ = u) (Q : ℕ) (mark : X → Y → Prop)
    {ε : ℝ} (rate : ∀ x, FractionLE (mark x) ε) (hε : 0 ≤ ε) :
    probability A op Q (markedFrame p d frame mark) ≤
      16 * ((Q+1+budget p : ℕ) : ℝ)^2 * ε + 2 * (budget p : ℝ) / Fintype.card Y := by
  apply trace_bound (program p d frame y₀) mark rate hε A op x₀ y₀ hop Q (budget p)
  · exact fun _ => queryBound_verify p d _ _ _ _ _
  intro w H h
  let f := frame w
  obtain ⟨ok,a,enc,x,mem,hit⟩ := h
  obtain ⟨b,eb,_,tr⟩ := accepted_trace p d f.commitment f.point f.value y₀ f.bytes H ok
  have ha : a = b := Option.some.inj
    ((Wire.decode_encode_opening _ _ _ _ enc).symm.trans (Wire.decode_encode_opening _ _ _ _ eb))
  subst b
  refine ⟨x, H x, ?_, hit⟩
  change (x,H x) ∈ OracleReplay.trace H (verify p d y₀ f.commitment f.point f.value f.bytes)
  rw [tr]
  exact List.mem_map.mpr ⟨x,mem,rfl⟩

end Cryptix.CertiAkita.Qrom
