import CryptixProofs.CertiAkita.V7RecordBook

/-!
# Charging a decoded test on the physical complement

The output selects inputs to a path. The predicate priced at a given
history can only inspect that history and the frozen side table. Its
reconstruction need only be unique among histories that can witness
the event. Malformed outputs get a total path of the same length.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)
open Oracle (FractionLE)
abbrev Input := Sponge.Attempt × Header × Shard

def selected (o : Option Sponge.Attempt) : Option Input := do
  let a ← o
  let h ← a.batch.preamble.headers[0]?
  let π ← a.batch.proofs[0]?
  return (a,h,π)

theorem selected_eq {o : Option Sponge.Attempt} {a : Sponge.Attempt} {h : Header} {π : Shard}
    (ha : o = some a) (hh : a.batch.preamble.headers[0]? = some h)
    (hp : a.batch.proofs[0]? = some π) : selected o = some (a,h,π) := by
  simp only [selected,ha,bind,Option.bind_some,hh,hp]
  rfl

section Predicate
variable {Y Z : Type} [Fintype Z] {ε : ℝ} (D : Y → Prop) (test : Y → Z → Prop)

theorem unique_cost (positive : 0 ≤ ε)
    (price : ∀ u, D u → FractionLE (test u) ε)
    (unique : ∀ u v, D u → D v → test u = test v) :
    FractionLE (fun x => ∃ u, D u ∧ test u x) ε := by
  by_cases ok : ∃ u, D u
  · obtain ⟨u,hu⟩ := ok
    refine (price u hu).mono_left ?_
    rintro x ⟨v,hv,h⟩
    rwa [unique u v hu hv]
  · exact (FractionLE.false.mono_right positive).mono_left
      fun _ h => ok ⟨h.choose,h.choose_spec.1⟩
end Predicate

variable {sys : System5} {extra n t : ℕ} {W : Type}

structure Program (sys : System5) (extra n slots : ℕ)
    (e : Chain.Address (Parent sys extra) slots ↪ Right sys extra) where
  start : Restriction.Extra e
  path : (Restriction.Extra e → Reply) → Input → Chain.Steps (Parent sys extra)
  copied : ∀ G x, Chain.copied (prev sys extra) (path G x)
  size : ∀ G x, (path G x).length = n
  mark : (Restriction.Extra e → Reply) → List (Parent sys extra) → Row slots → Prop

namespace Program
variable {e : Chain.Address (Parent sys extra) t ↪ Right sys extra}
    (D : Program sys extra n t e) (read : W → Option Sponge.Attempt)

def choose (G : Restriction.Extra e → Reply) (w : W) :=
  match selected (read w) with
  | some x => D.path G x
  | none => List.replicate n (put sys extra 0 ByteArray.empty)

theorem choose_length (G : Restriction.Extra e → Reply) (w : W) :
    (D.choose read G w).length = n := by
  rw [choose]
  split
  · exact D.size ..
  · exact List.length_replicate ..

theorem choose_copied (G : Restriction.Extra e → Reply) (w : W) :
    Chain.copied (prev sys extra) (D.choose read G w) := by
  rw [choose]
  split
  · exact D.copied G _
  · intro f h d
    obtain rfl := (List.mem_replicate.mp h).2
    exact put_prev ..

attribute [local irreducible] Qrom.probability Chain.price Chain.book

theorem bound [Fintype W] {ε : ℝ} (positive : 0 ≤ ε)
    (rare : ∀ G ms, FractionLE (D.mark G ms) ε)
    (P : W → World sys extra → Prop)
    (covers : ∀ G F w, P w (Restriction.merge e G F) →
      ∃ x, selected (read w) = some x ∧
        let p := Chain.book F (D.path G x) [] (G D.start)
        D.mark G p.1 (fun i => F (.inr (((),p.2),i))))
    (M : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability M Qrom.xor Q P ≤ Chain.price Q (n+1) ε := by
  let x : Chain.Address (Parent sys extra) t :=
    .inr (((),Cryptix.CertiBlake2b.Digest64.zero),0)
  refine Restriction.conditioned e M Qrom.xor Q _ _ x D.start ?_
  intro G U _ out A
  refine le_trans ?_ (Chain.estimate (prev sys extra) n (D.mark G) (D.choose read G ∘ out)
    (G D.start) A Q positive (fun ms _ => rare G ms)
    (fun u => D.choose_copied read G (out u)) (fun u => D.choose_length read G (out u)))
  apply OuterAir.Paired.Public.mono
  intro u F h
  obtain ⟨x,found,mark⟩ := covers G F (out u) h
  simp only [Chain.hit,Function.comp_apply,choose,found]
  exact mark

end Program
end Cryptix.CertiAkita.V7.Recovery
