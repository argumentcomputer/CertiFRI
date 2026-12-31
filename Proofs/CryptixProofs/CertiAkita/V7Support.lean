import CryptixProofs.CertiAkita.V7SupportTrace
import CryptixProofs.CertiAkita.V7Checked

/-!
# Tighter support for the entire finite v7 batch verifier

The compiled trace and its lazy log see only single-digest chunks.
On a covered attempt the existing domain check supplies the size
limits. The field and bit answers at every unused address can be
changed arbitrarily, with no change to the guarded acceptance event.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Support

open Cryptix.CertiFRI Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge)
open scoped Classical
open OracleComp
open GoldilocksExt5 (starkModel)
open scoped Cryptix.CertiAkita.V7.Sponge

variable (sys : System5) (b : BatchBounds) (init : Digest64)

abbrev Key := {x : V7.Sponge.X sys b // Short x.val}
abbrev Small := {x : Checked.Index sys b // Short x.1.val}

abbrev narrow :=
  restricted (F := Goldilocks) (E := GoldilocksExt5) (D := Digest64) (K := Fp5Model)
    Short (V7.Sponge.steps b) (V7.Sponge.chunks sys b) (V7.Sponge.rows sys)

theorem in_domain {nr ns w : ℕ}
    (multi : Bool) (cap : multi = true → 0 < sys.fri.maxLogArity) (fixed : sys.FixedOk)
    (f : ∀ q, STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model nr ns w q)
    (a : V7.Sponge.Attempt) (accepted : batchPinnedPrunedSpongeAccepts init starkModel
      sys multi f a = true) (covered : BatchCoveredPinned sys b.toBounds a) :
    CompInDomain (narrow sys b) (batchComp init starkModel sys b.toBounds multi a) f :=
  (batch init starkModel sys b.toBounds multi a).restrict
    (compInDomain_batchComp_of_accepts init starkModel sys b.toBounds multi cap fixed
      f a accepted covered)

theorem clean_support (a : V7.Sponge.Attempt) :
    Only (fun x => Short x.val) (V7.Sponge.cleanProgram sys b init a) :=
  (batch init starkModel sys b.toBounds true a).compiled (V7.Sponge.bridge sys b)

theorem trace {a : V7.Sponge.Attempt} {H : V7.Sponge.X sys b → V7.Sponge.Y sys}
    {x : V7.Sponge.X sys b} {y : V7.Sponge.Y sys}
    (mem : (x,y) ∈ OracleReplay.trace H (V7.Sponge.cleanProgram sys b init a)) :
    Short x.val ∧ H x = y :=
  (clean_support sys b init a).trace mem

variable {a : V7.Sponge.Attempt} {H G : V7.Sponge.X sys b → V7.Sponge.Y sys}

theorem logged (cap : 0 < sys.fri.maxLogArity) (fixed : sys.FixedOk)
    (covered : BatchCoveredPinned sys b.toBounds a)
    (accepted : batchPinnedPrunedSpongeAccepts init starkModel sys true
      (V7.Sponge.oracle sys b H) a = true) :
    let c := batchComp (fslots := 32) (slots := sys.fri.numQueries+1) (width := 32)
      init starkModel sys b.toBounds true a
    ∃ l, Outcome c [] (c.run (V7.Sponge.oracle sys b H)) l ∧
      ∀ q v, l.dlookup q = some v →
        Short q ∧ V7.Sponge.oracle sys b H q = v ∧
        ∃ x, V7.Sponge.encode sys b q = some x ∧
          (x,H x) ∈ OracleReplay.trace H (V7.Sponge.cleanProgram sys b init a) := by
  obtain ⟨l,out,lookups⟩ := V7.Sponge.clean_outcome sys b init cap fixed covered accepted
  exact ⟨l,out,fun q v hit =>
    ⟨(batch init starkModel sys b.toBounds true a).lookup out hit,lookups q v hit⟩⟩

theorem accept_congr (cap : 0 < sys.fri.maxLogArity) (fixed : sys.FixedOk)
    (main : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (covered : BatchCoveredPinned sys b.toBounds a)
    (agree : ∀ x : Key sys b, H x.val = G x.val) :
    batchPinnedPrunedSpongeAccepts init starkModel sys true (V7.Sponge.oracle sys b H) a =
    batchPinnedPrunedSpongeAccepts init starkModel sys true (V7.Sponge.oracle sys b G) a := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro yes
    refine V7.Sponge.accept_congr sys b init cap fixed main covered yes ?_
    intro x y mem
    obtain ⟨hx,eq⟩ := trace sys b init mem
    exact (agree ⟨x,hx⟩).symm.trans eq
  · intro yes
    refine V7.Sponge.accept_congr sys b init cap fixed main covered yes ?_
    intro x y mem
    obtain ⟨hx,eq⟩ := trace sys b init mem
    exact (agree ⟨x,hx⟩).trans eq

open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)

def restrict (H : Checked.Index sys b → Checked.D) : Small sys b → Checked.D :=
  fun x => H x.val

def extend (g : Small sys b → Checked.D) (x : Checked.Index sys b) : Checked.D :=
  if h : Short x.1.val then g ⟨x,h⟩ else .zero

theorem restrict_extend (g : Small sys b → Checked.D) :
    restrict sys b (extend sys b g) = g := by
  funext x
  rw [restrict,extend,dite_eq_left x.property]

theorem checked_congr (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true) (a : V7.Sponge.Attempt)
    {F G : Checked.Index sys b → Checked.D} (agree : ∀ i : Small sys b, F i.val = G i.val) :
    Checked.Accepted sys b init a F ↔ Checked.Accepted sys b init a G := by
  obtain ⟨ad,_,_⟩ := (Profile.prepared_iff ..).mp prepared
  have good := V7.Sponge.conditions _ _ key
  unfold Checked.Accepted Checked.oracle
  apply and_congr_right
  intro fit
  refine iff_of_eq (congrArg (· = true)
    (accept_congr (Profile.capped sys) b init (Nat.lt_trans (by decide) ad.multi)
      good.fixed good.main (Checked.coverage sys b a fit) ?_))
  intro x
  have row : Function.curry (toP3Digest ∘ F) x.val = Function.curry (toP3Digest ∘ G) x.val := by
    funext i
    exact congrArg toP3Digest (agree ⟨(x.val,i),x.property⟩)
  exact congrArg (Pool.raw (Profile.capped sys).fri) row

/-- Replace every off-support value at once. The success predicate
already includes batch coverage, hence this holds for every attempt. -/
theorem checked_iff (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (a : V7.Sponge.Attempt) (F : Checked.Index sys b → Checked.D) :
    Checked.Accepted sys b init a F ↔
      Checked.Accepted sys b init a (extend sys b (restrict sys b F)) := by
  apply checked_congr sys b init prepared key a
  intro i
  rw [extend,dite_eq_left i.property]
  rfl

theorem bad_iff (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true) {W : Type}
    (attempt : W → Option V7.Sponge.Attempt) (w : W) (F : Checked.Index sys b → Checked.D) :
    Checked.bad sys b init attempt w F ↔
      Checked.bad sys b init attempt w (extend sys b (restrict sys b F)) := by
  unfold Checked.bad
  exact exists_congr fun a => and_congr Iff.rfl
    (and_congr (checked_iff sys b init prepared key a F) Iff.rfl)

end Cryptix.CertiAkita.V7.Support
