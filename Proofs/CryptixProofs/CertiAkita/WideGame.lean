import CryptixProofs.CertiAkita.WidePrice
import CryptixProofs.CertiAkita.WideRecord

/-!
# The wide verifier's sampled bus test on submitted proof bytes

The prover can choose the packet, its shape and the root. The public
statement and interpretation for each commitment precede the game.
The three-query recorder starts from the submitted bytes. It records
the challenger prefix, not the full GKR proof or the Akita opening.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideBalance

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom
open BlindedHop.Weighted
open scoped Classical
open WideAir (Public Obligations shape? readFrame? prepareWith)
open WideAirPrefix (Receipt)

structure Packet where
  ctx : ByteArray
  pcs : ByteArray
  air : ByteArray

def Packet.recorder (b : Packet) (x : Public) : WhirComp Unit :=
  match shape? x b.ctx with
  | none => .pure ()
  | some s =>
    match readFrame? s b.ctx b.pcs with
    | none => .pure ()
    | some p => record s b.ctx p.root

theorem Packet.bound (b : Packet) (x : Public) : (b.recorder x).QueryBound 3 := by
  unfold recorder
  split
  · exact queryBound_pure_whir _ _
  split
  · exact queryBound_pure_whir _ _
  exact calls _ _ _

def Packet.run (b : Packet) (x : Public) (D : Table) :=
  prepareWith (db D) x b.ctx b.pcs b.air

variable {b : Packet} {x : Public} {D : Table} {o : Obligations} {p : Policy}

theorem Packet.addresses (run : b.run x D = some o) :
    b.recorder x = record o.shape b.ctx o.pcs.root := by
  have hit := (WideAir.prepare_iff (db D) x b.ctx b.pcs b.air o.shape o.pcs o.air).mp run
  simp only [Packet.recorder,hit.1,hit.2.1]

def Accurate (p : Policy) (D : Table) (x : Public) (b : Packet) (o : Obligations) :=
  ∃ α β, Receipt (db D) x b.ctx b.air o.shape o.pcs.root α β ∧
    ¬ first (p.items o.pcs.root) α.toModel ∧ ¬ second (p.items o.pcs.root) α.toModel β.toModel

theorem accurate {H : Answers} (run : b.run x D = some o)
    (all : AllQueriesInDb H D (b.recorder x)) (ok : ¬ Trouble (mark p) D) :
    Accurate p D x b o := by
  obtain ⟨α,β,r⟩ := WideAirPrefix.prepared run
  rw [Packet.addresses run] at all
  exact ⟨α,β,r,good_draws r all ok⟩

/-- For the same successful draws, the actual signed rational equality
suffices for memory semantics. The equality is an obligation of the
remaining GKR, opening and raw layout argument. -/
theorem Accurate.memory (h : Accurate p D x b o)
    {trace : List WideMemory.Row} {size : ℕ} {other : List WideSupply.Triple}
    {rest : List WideMemory.Item}
    (layout : WideMemory.Layout trace size other rest (p.items o.pcs.root))
    (rows : trace.length ≤ 2^32) (extra : other.length ≤ 32 * trace.length)
    (fit : size ≤ 2^24)
    (zero : ∀ α β, Receipt (db D) x b.ctx b.air o.shape o.pcs.root α β →
      rational (p.items o.pcs.root) α.toModel β.toModel = 0) :
    WideMemory.Sound trace size := by
  obtain ⟨α,β,r,g₁,g₂⟩ := h
  exact sound layout rows extra fit g₁ g₂ (fun _ => zero α β r)

variable {W : Type*} (p : Policy) (x : Public) (input : Adv W → Packet)

def comp (a : Adv W) := (input a).recorder x

def Error (nv : ℕ) (st : Outcome W nv) :=
  let bytes := input (verSavedAdv st.1)
  ∃ out, bytes.run x st.2 = some out ∧ ¬ Accurate p st.2 x bytes out

theorem split_error (nv : ℕ) (st : Outcome W nv) (h : Error p x input nv st) :
    Trouble (mark p) st.2 ∨ Missing (comp x input) nv st := by
  obtain ⟨o,run,bad⟩ := h
  by_cases hit : Trouble (mark p) st.2
  · exact .inl hit
  right
  rintro ⟨H,all⟩
  exact bad (accurate run all hit)

variable [Fintype W] {advU : ℕ → QState (Adv W) → QState (Adv W)}
    (hAdvU : ∀ k, IsUnitary (advU k)) {ψ₀ : QState (Adv W)}
    (hψ : IsUnitState ψ₀) (q : ℕ)

/-- A composable price when the caller reserves more than three
queries for this same recording program. -/
theorem error_bound (nv : ℕ) (hn : 3 ≤ nv) :
    measProb (Error p x input nv) (experiment (comp x input) hAdvU hψ q nv) ≤
      charge (q+nv) + 2 * (nv:ℝ) / Fintype.card WhirQromY :=
  outcome_le p _ hAdvU hψ q nv _ (fun a => ((input a).bound x).mono hn)
    (split_error p x input nv)

theorem prefix_bound (small : q+3 ≤ 2^64) :
    measProb (Error p x input 3) (experiment (comp x input) hAdvU hψ q 3) ≤
      budget (q+3) :=
  (error_bound p x input hAdvU hψ q 3 le_rfl).trans (by
    simpa only [Nat.cast_ofNat] using fits q small)

end Cryptix.CertiAkita.WideBalance
