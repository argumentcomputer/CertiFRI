import CryptixProofs.CertiAkita.V7Pool
import CryptixProofs.CertiAkita.V7Witness
import CryptixProofs.CertiAkita.ProductPadVector

/-!
# A bounded array of independent 512-bit values at each sponge address

The field fallback in the auxiliary simulation is used to obtain an
exactly balanced total oracle. The default in the digest-only oracle
is deterministic. At every address where the actual sampler succeeds
on each of its 32 disjoint tapes, all choices of fallback agree with
the deterministic default. The exceptional event has an explicit bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Pool

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.Oracle.Program
open V7Sample (extModel)
open scoped Classical

set_option exponentiation.threshold 2048

variable (p : FriParams)

def lost (ds : Blocks p) := ∃ i, extModel ((split p ds).1 i) = none

def raw (ds : Blocks p) : Digest64 × Coins 32 (p.numQueries+1) 32 :=
  (ds 0,(fun i => (extModel ((split p ds).1 i)).getD 0),bit p ds)

def filled (a : Bank p) : Digest64 × Coins 32 (p.numQueries+1) 32 :=
  (digest p a,coin p a)

theorem correct (a : Bank p) (clean : ¬lost p (real p a)) :
    raw p (real p a) = filled p a := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  have some : (extModel ((split p (real p a)).1 i)).isSome :=
    Option.isSome_iff_ne_none.mpr fun h => clean ⟨i,h⟩
  obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp some
  exact (congrArg (fun o => Option.getD o (0 : Fp5Model)) h).trans
    (on_success p a i h).symm

private theorem by_average {U : Type} [Fintype U] [Nonempty U]
    {test : U → Prop} [DecidablePred test] {e : ℝ}
    (h : avg (fun u => if test u then (1:ℝ) else 0) < e) : FractionLE test e := by
  rw [avg_indicator] at h
  exact fractionLE_iff_card_filter.mpr
    ((div_le_iff₀ (by positivity : 0 < (Fintype.card U:ℝ))).mp h.le)

attribute [local irreducible] extModel

private theorem rejected : FractionLE (fun b => extModel b = none) (5 / (2:ℝ)^2048) := by
  apply by_average
  rw [V7Sample.extModel_none,←V7Sample.ext64.1,show (2048 : ℕ) = 32*64 from rfl]
  change avg (fun t : V7Sample.Tape (5*64) =>
    if V7Sample.ext 64 t = none then (1:ℝ) else 0) < 5 / 2^(32*64)
  generalize h : (64:ℕ) = n
  exact V7Sample.ext_lt (n := n) (by omega)

theorem part (i : Fin 32) :
    Balanced (fun ds : Blocks p => (split p ds).1 i) := by
  have tail : Balanced (fun ds : Blocks p => fun j : Fin (Tape.lanes (Tape.groups p)) => ds j.succ) :=
    Balanced.precomp_injective (Fin.succ_injective _)
  exact (Balanced.eval i).comp (Balanced.fst.comp
    ((Balanced.of_equiv (Tape.split (Tape.groups p))).comp tail))

theorem rate : FractionLE (lost p) (160 / (2:ℝ)^2048) := by
  have h := FractionLE.exists_mem_list (p := fun (i : Fin 32) ds =>
    extModel ((split p ds).1 i) = none) (List.finRange 32)
    (fun i _ => rejected.comap (part p i))
  refine (h.mono_left ?_).mono_right ?_
  · rintro ds ⟨i,ok⟩
    exact ⟨i,List.mem_finRange _,ok⟩
  · rw [List.length_finRange,Nat.cast_ofNat]
    exact le_of_eq (by ring)

theorem space : 2^512 ≤ Fintype.card (Bank p) := by
  let inj := fun d : Digest64 => fun _ : Fin (length p) => (d,(0:Fp5Model))
  have e : Function.Injective inj := fun _ _ h => congrArg Prod.fst (congrFun h 0)
  exact card_digest64.ge.trans (Fintype.card_le_of_injective _ e)

end Cryptix.CertiAkita.V7.Pool
