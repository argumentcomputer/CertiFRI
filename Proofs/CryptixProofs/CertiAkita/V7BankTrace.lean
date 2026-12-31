import CryptixProofs.CertiAkita.V7Bank
import CryptixProofs.CertiAkita.V7Clean
import CryptixProofs.CertiAkita.V7System

/-!
# Coupling deterministic and balanced fallback on the actual query trace

An empty input trace has no rejection cost. Every adaptive step
records the full virtual answer only at the address it just queried.
On an accepted covered batch this is enough to preserve every
verifier test when changing unobserved answers.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Sponge

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle
open OracleReplay (trace)
open scoped Classical

set_option exponentiation.threshold 2048

variable (sys : System5) (b : BatchBounds)
abbrev Padded := X sys b → Pool.Bank sys.fri
abbrev Trial := OracleComp (fun _ : X sys b => Y sys) Bool

def rawOracle (H : Padded sys b) (x : X sys b) : Y sys :=
  Pool.raw sys.fri (Pool.real sys.fri (H x))

def filledOracle (H : Padded sys b) := Pool.filled sys.fri ∘ H

def lift : Trial sys b → OracleComp (fun _ : X sys b => Pool.Bank sys.fri) Bool
  | .pure z => .pure z
  | .queryBind x k => .queryBind x fun y => lift (k (Pool.raw sys.fri (Pool.real sys.fri y)))

theorem lift_cost (t : Trial sys b) {N : ℕ} (ok : t.QueryBound N) :
    (lift sys b t).QueryBound N := by
  induction t generalizing N with
  | pure => exact OracleComp.queryBound_pure ..
  | queryBind x k ih =>
    cases N with
    | zero => exact False.elim ok
    | succ n => exact fun _ => ih _ (ok _)

theorem lift_trace (t : Trial sys b) (H : Padded sys b) :
    trace (rawOracle sys b H) t =
      (trace H (lift sys b t)).map (fun e => (e.1,Pool.raw sys.fri (Pool.real sys.fri e.2))) := by
  induction t with
  | pure => rfl
  | queryBind x k ih =>
    simp only [lift,trace,rawOracle,ih,List.map_cons]

private theorem value {X Y α : Type} {t : OracleComp (fun _ : X => Y) α} {H : X → Y}
    {x : X} {y : Y} (mem : (x,y) ∈ trace H t) : H x = y := by
  induction t with
  | pure => cases mem
  | queryBind z k ih =>
    rw [trace,List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|tail
    · rfl
    · exact ih _ tail

def rejected (t : Trial sys b) (H : Padded sys b) :=
  ∃ x y, (x,y) ∈ trace H (lift sys b t) ∧ Pool.lost sys.fri (Pool.real sys.fri y)

theorem agree {t : Trial sys b} {H : Padded sys b} (clean : ¬ rejected sys b t H)
    (x : X sys b) (y : Y sys) (mem : (x,y) ∈ trace (rawOracle sys b H) t) :
    filledOracle sys b H x = y := by
  rw [lift_trace] at mem
  obtain ⟨⟨z,a⟩,asked,h⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have ok : ¬ Pool.lost sys.fri (Pool.real sys.fri a) :=
    fun bad => clean ⟨z,a,asked,bad⟩
  change Pool.filled sys.fri (H z) = _
  rw [value asked]
  exact (Pool.correct sys.fri a ok).symm

theorem real_balanced (p : FriParams) : Balanced (Pool.real p) :=
  Balanced.fst.postcomp

theorem rare (p : FriParams) :
    FractionLE (fun a => Pool.lost p (Pool.real p a)) (1/(2:ℝ)^512) := by
  refine ((Pool.rate p).comap (real_balanced p)).mono_right ?_
  norm_num

theorem conditions (checked : FixedKey.check sys b = true) :
    Conditions (FixedKey.variant sys b) sys b := by
  have k := FixedKey.facts sys b checked
  exact ⟨k.hdecV,k.hshardV,k.plain,k.main,k.fixed,k.height⟩

variable {sys b}

theorem split {s : Schedule} (ad : s.Admits sys.fri) (key : FixedKey.check sys b = true)
    (init : Digest64) (a : Attempt) (H : Padded sys b)
    (bad : forged sys b init a (rawOracle sys b H)) :
    forged sys b init a (filledOracle sys b H) ∨
      rejected sys b (cleanProgram sys b init a) H := by
  by_cases hit : rejected sys b (cleanProgram sys b init a) H
  · exact .inr hit
  have k := conditions sys b key
  exact .inl (forged_congr sys b init (Nat.lt_trans (by decide) ad.multi)
    k.fixed k.main bad (agree sys b hit))

end Cryptix.CertiAkita.V7.Sponge
