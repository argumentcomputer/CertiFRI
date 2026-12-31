import CryptixProofs.CertiAkita.V7SupportBatch

/-!
# Subfield support of the compiled multi-arity verifier

The support predicate simultaneously checks challenge chunk shape and
leaf-row coordinates. Each recorded leaf therefore has the base-row
byte representation. The extension-only fallback in the abstract
Merkle oracle is never needed by these queries.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Support

open Cryptix.CertiFRI Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge)
open scoped Classical
namespace Rows

open OracleComp
open GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open scoped Cryptix.CertiAkita.V7.Sponge

variable (sys : System5) (b : BatchBounds) (init : Digest64)

abbrev Small := {i : Checked.Index sys b // Good i.1.val}

def includeKey (i : Small sys b) : Support.Small sys b :=
  ⟨i.val,short i.property⟩

theorem includeKey_inj : Function.Injective (includeKey sys b) :=
  fun _ _ h => Subtype.ext (congrArg (fun i : Support.Small sys b => i.val) h)

abbrev narrow := restricted Good (V7.Sponge.steps b) (V7.Sponge.chunks sys b) (V7.Sponge.rows sys)

theorem in_domain {nr ns w : ℕ} (cap : 0 < sys.fri.maxLogArity) (fixed : sys.FixedOk)
    (f : ∀ q, STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model nr ns w q)
    (a : V7.Sponge.Attempt) (accepted : batchPinnedPrunedSpongeAccepts init starkModel
      sys true f a = true) (covered : BatchCoveredPinned sys b.toBounds a) :
    CompInDomain (narrow sys b) (batchComp init starkModel sys b.toBounds true a) f :=
  (batch init sys b.toBounds a).restrict
    (compInDomain_batchComp_of_accepts init starkModel sys b.toBounds true
      (fun _ => cap) fixed f a accepted covered)

theorem clean_support (a : V7.Sponge.Attempt) :
    Only (fun x => Good x.val) (V7.Sponge.cleanProgram sys b init a) :=
  (batch init sys b.toBounds a).compiled (V7.Sponge.bridge sys b)

variable {a : V7.Sponge.Attempt} {F : V7.Sponge.X sys b → V7.Sponge.Y sys}

theorem trace {x : V7.Sponge.X sys b} {y : V7.Sponge.Y sys}
    (mem : (x,y) ∈ OracleReplay.trace F (V7.Sponge.cleanProgram sys b init a)) :
    Good x.val ∧ F x = y :=
  (clean_support sys b init a).trace mem

theorem leaf {x : V7.Sponge.X sys b} {y : V7.Sponge.Y sys} {r : Row}
    (mem : (x,y) ∈ OracleReplay.trace F (V7.Sponge.cleanProgram sys b init a))
    (query : x.val = .other (.rows r)) :
    Base r ∧ V7.Merkle.rowBytes r =
      Cryptix.Merkle.Blake2b8Way.baseRowBytes (r.map V7.Merkle.project) := by
  have h := (trace sys b init mem).1
  rw [query] at h
  exact ⟨h,row_bytes h⟩

theorem logged (cap : 0 < sys.fri.maxLogArity) (fixed : sys.FixedOk)
    (covered : BatchCoveredPinned sys b.toBounds a)
    (accepted : batchPinnedPrunedSpongeAccepts init starkModel sys true
      (V7.Sponge.oracle sys b F) a = true) :
    let c := batchComp (fslots := 32) (slots := sys.fri.numQueries+1) (width := 32)
      init starkModel sys b.toBounds true a
    ∃ l, Outcome c [] (c.run (V7.Sponge.oracle sys b F)) l ∧
      ∀ q v, l.dlookup q = some v →
        Good q ∧ V7.Sponge.oracle sys b F q = v ∧
        ∃ x, V7.Sponge.encode sys b q = some x ∧
          (x,F x) ∈ OracleReplay.trace F (V7.Sponge.cleanProgram sys b init a) := by
  obtain ⟨l,out,lookups⟩ := V7.Sponge.clean_outcome sys b init cap fixed covered accepted
  exact ⟨l,out,fun q v hit => ⟨(batch init sys b.toBounds a).lookup out hit,lookups q v hit⟩⟩

private theorem transfer (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    {L R : Checked.Index sys b → Checked.D}
    (agree : ∀ i : Small sys b, L i.val = R i.val)
    (accepted : Checked.Accepted sys b init a L) :
    Checked.Accepted sys b init a R := by
  obtain ⟨ad,_,_⟩ := (Profile.prepared_iff ..).mp prepared
  have good := V7.Sponge.conditions _ _ key
  refine ⟨accepted.1,V7.Sponge.accept_congr (Profile.capped sys) b init
    (Nat.lt_trans (by decide) ad.multi) good.fixed good.main
    (Checked.coverage sys b a accepted.1) accepted.2 ?_⟩
  intro x y mem
  obtain ⟨q,eq⟩ := trace (Profile.capped sys) b init mem
  have same : Function.curry (toP3Digest ∘ L) x = Function.curry (toP3Digest ∘ R) x := by
    funext i
    exact congrArg toP3Digest (agree ⟨(x,i),q⟩)
  exact (congrArg (Pool.raw (Profile.capped sys).fri) same).symm.trans eq

theorem checked_congr (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true) (a : V7.Sponge.Attempt)
    {L R : Checked.Index sys b → Checked.D} (agree : ∀ i : Small sys b, L i.val = R i.val) :
    Checked.Accepted sys b init a L ↔ Checked.Accepted sys b init a R :=
  ⟨transfer sys b init prepared key agree,transfer sys b init prepared key fun i => (agree i).symm⟩

end Rows

end Cryptix.CertiAkita.V7.Support
