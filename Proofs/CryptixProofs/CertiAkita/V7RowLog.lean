import CryptixProofs.CertiAkita.V7PcsPartPrice
import CryptixProofs.CertiAkita.V7SupportRows

/-!
# Reading committed rows from recorded physical Merkle evaluations

A record stores a base-coordinate row or a digest pair with its
digest. The ordinary CertiFRI opening relation is used on a log with
no challenge entries. Only collisions *within the supplied log* are
excluded by the deterministic binding lemma.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLog

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Merkle
open Cryptix.CertiFRI.Oracle OracleComp MerkleRO
open Cryptix.CertiBlake2b.P3Bridge
open PcsStep (Frame Run)
open WireHash (Table Label Reply merklePart)
open scoped Classical

abbrev Query := V7.Merkle.Query
abbrev Log := List (Query × Digest64)
abbrev Answer := Cryptix.CertiFRI.Sponge.HashOnlyAnswer Fp5Model Digest64
abbrev Program (α : Type) := OracleComp Answer α
abbrev Tree := PrefixPrice.Tree

def key (q : Query) := WireHash.label (.inr (.inl q))

theorem key_injective : Function.Injective key := by
  intro q r h
  exact Sum.inl.inj (Sum.inr.inj (WireHash.injective h))

theorem evaluation (H : Table) (q : Query) : toP3Digest (H (key q)) = merklePart H q := rfl

def entry (x : Query × Digest64) : Sigma Answer := ⟨.other x.1,x.2⟩

def entries (l : Log) : Oracle.Log Answer := l.map entry

def lookup (l : Log) (q : Query) := hashLookup (entries l) q

def com (l : Log) : DrawPins.Rows := committedRow (entries l)

def Collision (l : Log) :=
  ∃ q r d, (q,d) ∈ l ∧ (r,d) ∈ l ∧ q ≠ r

def Coherent (l : Log) (T : Tree) :=
  ∀ q d, (q,d) ∈ l → T q = d

def Distinct (l : Log) := (l.map Prod.fst).Nodup

variable {l : Log} {q : Query} {d : Digest64}

theorem clean (h : ¬ Collision l) : ¬ LogCollision hashObs (entries l) := by
  rintro ⟨a,ha,b,hb,ne,z,e,f⟩
  obtain ⟨⟨x,u⟩,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨y,v⟩,hy,rfl⟩ := List.mem_map.mp hb
  change some u = some z at e
  change some v = some z at f
  obtain rfl := Option.some.inj e
  obtain rfl := Option.some.inj f
  refine h ⟨x,y,_,hx,hy,?_⟩
  rintro rfl
  exact ne rfl

theorem lookup_mem (h : lookup l q = some d) : (q,d) ∈ l := by
  obtain ⟨⟨x,u⟩,hx,same⟩ := List.mem_map.mp (mem_of_hashLookup h)
  have first : (FSQuery.other x : FSQuery Empty (fun _ => PUnit) Query) = .other q :=
    congrArg Sigma.fst same
  obtain rfl := FSQuery.other.inj first
  obtain rfl : u = d := eq_of_heq (Sigma.mk.inj same).2
  exact hx

theorem nodup (h : Distinct l) : (entries l).NodupKeys := by
  change ((entries l).map Sigma.fst).Nodup
  rw [entries,List.map_map]
  have inj : Function.Injective (FSQuery.other : Query → FSQuery Empty (fun _ => PUnit) Query) :=
    fun _ _ e => FSQuery.other.inj e
  unfold Distinct at h
  have distinct := List.Nodup.map inj h
  rw [List.map_map] at distinct
  exact distinct

theorem lookup_of_mem (unique : Distinct l) (hit : (q,d) ∈ l) :
    lookup l q = some d :=
  hashLookup_of_mem (nodup unique) (List.mem_map.mpr ⟨(q,d),hit,rfl⟩)

theorem of_lookup {r : Query} (old : lookup l q = some d) (new : lookup l r = some d)
    (ne : q ≠ r) : Collision l := ⟨q,r,d,lookup_mem old,lookup_mem new,ne⟩

theorem physical_collision {H : Table} (same : Coherent l (merklePart H)) (hit : Collision l) :
    ∃ q r d, (q,d) ∈ l ∧ (r,d) ∈ l ∧ key q ≠ key r ∧ H (key q) = H (key r) := by
  obtain ⟨q,r,d,hq,hr,ne⟩ := hit
  exact ⟨q,r,d,hq,hr,fun e => ne (key_injective e),
    toP3Digest_injective ((same q d hq).trans (same r d hr).symm)⟩

end Cryptix.CertiAkita.V7.RowLog
