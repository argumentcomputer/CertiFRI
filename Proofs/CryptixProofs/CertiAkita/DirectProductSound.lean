import CryptixProofs.CertiAkita.DirectProductMark

/-!
# Backward propagation along the product transcript

The last private evaluation is the flat MLE on exactly the registered
column, not an externally chosen weight. With this endpoint fixed,
the absence of a marked answer implies all five openings as well as
the lower matrix identity for every batching scalar.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape shape lanes Opened)
open QuadSuccessor.Radix16
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

open Fp128 (le le_size)
open DigitCheck (Edge Ready frame_size frame_nil frame_inj)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace)
open scoped Classical

open DigitCheck (Program andThen? run_next)

variable {x : Input} {G H : Hash} {e : Edge} {V : TraceLine.Register} {p : Instance}
  {sc raw : ByteArray} {α : Type}

def Clean (x : Input) (G : Hash) (e : Edge) (V : TraceLine.Register) (H : Hash)
    (v : Program α) := ∀ z d, (z,d) ∈ trace H v → ¬marked x G e V z d

theorem Clean.ask {q : Query} {k : E → Program α} {out : α} (reg : Registered x G e p sc)
    (pre : q.pre = p.pre sc) (clean : Clean x G e V H (Product.ask e q k))
    (yes : (Product.ask e q k).run H = some out) :
    ∃ r, (k r).run H = some out ∧ Clean x G e V H (k r) ∧ ¬Intersection p (V p.image) q r := by
  by_cases live : q.live e
  · rw [Product.ask,dite_eq_left live,OracleComp.run_queryBind] at yes
    unfold Clean at clean
    rw [Product.ask,dite_eq_left live,trace] at clean
    cases hit : QuadDraw.draw? (H (addr e q live)) with
    | none => rw [hit] at yes;cases yes
    | some r =>
      simp only [hit] at yes clean
      exact ⟨r,yes,fun z d mem => clean z d (List.mem_cons_of_mem _ mem),
        fun bad => clean _ _ List.mem_cons_self ⟨q,live,p,sc,rfl,reg,pre,r,hit,bad⟩⟩
  · rw [Product.ask,dite_eq_right live,OracleComp.run_pure] at yes
    contradiction

theorem clean_walk {a : E} {off k : ℕ} {c last : Cursor} (reg : Registered x G e p sc)
    (len : c.point.length+k = p.layout.n+2)
    (safe : Clean x G e V H (walk e (p.pre sc) raw a k off c))
    (ok : (walk e (p.pre sc) raw a k off c).run H = some last)
    (finish : ¬Wrong (p.goal (V p.image) a) (cursor last) 0) :
    ¬Wrong (p.goal (V p.image) a) (cursor c) k := by
  induction k generalizing c off with
  | zero =>
    have eq : c = last := Option.some.inj ok
    rwa [eq]
  | succ k ih =>
    rw [walk] at safe ok
    split at ok
    · next lo hi rl rh =>
      rw [rl,rh] at safe
      obtain ⟨r,step,clean,avoid⟩ := safe.ask reg rfl ok
      have rest := ih (c:=advance c lo hi r) (by simp [advance];omega) clean step
      rw [cursor_advance] at rest
      intro wrong
      exact avoid ⟨p.low _ _,k,by simp only [cursor,List.length_map,Instance.goal,len],wrong,rest⟩
    · cases ok

theorem flat_eq (p : Instance) (v : Array F) (xs : List E) (len : xs.length = p.layout.n+2) :
    TraceLine.flat v xs = Fusion.eval (p.column v) (xs.map model) := by
  unfold TraceLine.flat Fusion.eval
  rw [len]
  rfl

theorem clean_pass {xs : List E} {y : E} (reg : Registered x G e p sc)
    (size : (V p.image).size = p.layout.active)
    (clean : Clean x G e V H (p.verify sc raw))
    (yes : (p.verify sc raw).run H = some (xs,y))
    (opened : model y = TraceLine.flat (V p.image) xs) : p.Holds (V p.image) := by
  rw [Instance.verify,reg.edge,play] at clean yes
  obtain ⟨a,run,safe,avoid⟩ := clean.ask reg rfl yes
  rw [run_next] at run
  obtain ⟨last,steps,finish⟩ := Option.bind_eq_some_iff.mp run
  rw [OracleComp.run_pure] at finish
  obtain ⟨v,_,finish⟩ := Option.bind_eq_some_iff.mp finish
  obtain ⟨_,gate,result⟩ := Option.bind_eq_some_iff.mp finish
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
  have checked : last.point.length = p.layout.n+2 ∧
      last.claim = p.publicWeight a last.point * v := by
    unfold guard at gate
    split at gate
    · assumption
    · cases gate
  have final : ¬Wrong (p.goal (V p.image) a) (cursor last) 0 := by
    apply not_ne_iff.mpr
    simp only [Instance.goal,cursor,cube,Instance.table,checked.2,QuadField.model_mul,
      model_real,opened,flat_eq p _ _ checked.1]
  unfold Clean andThen? at safe
  rw [OracleReplay.trace_bind,steps] at safe
  have cleanSteps : Clean x G e V H
      (walk e (p.pre sc) raw a (p.layout.n+2) 4 ⟨[],p.initial a⟩) :=
    fun z d mem => safe z d (List.mem_append_left _ mem)
  have start := clean_walk reg (by simp) cleanSteps steps final
  by_contra wrong
  exact avoid ⟨size,wrong,start⟩

end Cryptix.CertiAkita.Direct.Product
