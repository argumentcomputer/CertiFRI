import CryptixProofs.CertiAkita.ShellFold

/-!
# Shell fold tests along an adaptive classical verification transcript

A vector answer in the reduction contains every lane for one level
and transcript digest. The verifier receives only its requested digest.
The reduction preserves the output, order of requests, repeated queries
and the original query bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open OracleReplay (trace)
open scoped Classical
set_option exponentiation.threshold 512

abbrev ScalarProgram (p : Plan) := OracleComp (fun _ : Key p => Digest64)
abbrev Stream := Fin (2^64) → Digest64
abbrev StreamProgram (p : Plan) := OracleComp (fun _ : Site p => Stream)

variable {α : Type} (p : Plan)

def reroute : ScalarProgram p α → StreamProgram p α
  | .pure a => .pure a
  | .queryBind k next =>
    let (x,j) := (address p).symm k
    .queryBind x fun ds => reroute (next (ds j))

def scalar (H : Site p → Stream) (k : Key p) :=
  let t := (address p).symm k
  H t.1 t.2

theorem run_eq (c : ScalarProgram p α) (H : Site p → Stream) :
    (reroute p c).run H = c.run (scalar p H) := by
  induction c with
  | pure => rfl
  | queryBind k next ih => rw [reroute, OracleComp.run_queryBind,ih];rfl

private theorem reindex (c : ScalarProgram p α) (K : Key p → Digest64) :
    (reroute p c).run (Function.curry (K ∘ address p)) = c.run K :=
  run_eq p c _

theorem blake_eq (c : ScalarProgram p α) :
    (reroute p c).run (Function.curry (blake p ∘ address p)) = c.run (blake p) :=
  reindex p c _

theorem reroute_cost (c : ScalarProgram p α) {n : ℕ} (h : c.QueryBound n) :
    (reroute p c).QueryBound n := by
  induction c generalizing n with
  | pure => exact OracleComp.queryBound_pure ..
  | queryBind k next ih =>
    cases n with
    | zero => exact False.elim h
    | succ n => exact fun ds => ih _ (h (ds ((address p).symm k).2))

def site (k : Key p) : Site p := ((address p).symm k).1

theorem reroute_trace (c : ScalarProgram p α) (H : Site p → Stream) :
    trace H (reroute p c) = (trace (scalar p H) c).map fun t => (site p t.1,H (site p t.1)) := by
  induction c with
  | pure => rfl
  | queryBind k next ih =>
    simp only [reroute,trace,ih,List.map_cons]
    rfl

variable {W : Type} [Fintype W] (tests : ∀ x : Site p, Test (atSite p x))
  (verifier : W → ScalarProgram p α) (A : Qrom.Prover (Lane p) Digest64 W) (Q Nv : ℕ)

def badTrace (w : W) (H : Lane p → Digest64) :=
  ∃ k d, (k,d) ∈ trace (H ∘ (address p).symm) (verifier w) ∧
    (tests (site p k)).holds (fun i => H (site p k,i))

private theorem cost :
    16 * ((2*Q+1+Nv : ℕ) : ℝ)^2 * (1 / 2^265) + 2 * (Nv:ℝ) / 2^512 ≤
      33/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 := by
  push_cast
  have qpos : 0 ≤ (Q:ℝ) := Nat.cast_nonneg _
  have vpos : 0 ≤ (Nv:ℝ) := Nat.cast_nonneg _
  have pair := mul_nonneg qpos vpos
  nlinarith

theorem trace_bound (budget : ∀ w, (verifier w).QueryBound Nv) :
    Qrom.probability A Qrom.xor Q (badTrace p tests verifier) ≤
      33/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 := by
  let base : Site p := (⟨0,by cases p <;> simp [Plan.levels]⟩,Digest64.zero)
  have invol (d : Digest64) : Function.Involutive (Qrom.xor d) :=
    fun v => (Qrom.xor d).symm_apply_apply v
  let sim := Qrom.VectorOracle.simulator A Qrom.xor Digest64.zero
  let E := fun w (G : Site p → Stream) => badTrace p tests verifier w (Function.uncurry G)
  have transfer := Qrom.VectorOracle.probability_eq A Qrom.xor Digest64.zero Qrom.xor_blank invol Q E
  have h := Qrom.trace_bound (fun s => reroute p (verifier s.2.2))
    (fun x => (tests x).holds) (fun x => (tests x).rate) (by positivity) sim
    (Qrom.VectorOracle.operation Qrom.xor) base (fun _ => Digest64.zero)
    (fun u => funext fun i => Qrom.xor_blank (u i)) (2*Q) Nv
    (fun s G => E s.2.2 G) (fun _ => reroute_cost _ _ (budget _)) (by
      rintro s G ⟨k,d,seen,hit⟩
      refine ⟨site p k,G (site p k),?_,hit⟩
      rw [reroute_trace]
      exact List.mem_map.mpr ⟨(k,d),seen,rfl⟩)
  have inj : Function.Injective (fun d : Digest64 => fun _ : Fin (2^64) => d) :=
    fun _ _ he => congrFun he 0
  have card := Fintype.card_le_of_injective _ inj
  rw [Qrom.digest_card] at card
  exact (transfer.trans_le h).trans ((add_le_add le_rfl
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast card : (2:ℝ)^512 ≤ Fintype.card Stream))).trans (cost Q Nv))

end Cryptix.CertiAkita.Shallow
