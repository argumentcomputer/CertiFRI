import Cryptix.CertiAkita.Shallow
import Cryptix.CertiAkita.PairedPublicKey

/-!
# Preceding message and shallow unit-shell challenge addresses

The parent personalization is new. The 64-byte plan, level and lane
header is followed by the complete 320-byte public statement and then
the entire remaining prefix. The suffix consumes the rest of the
input. Parent lane zero supplies the actual link. Child lanes use
the original shallow challenge hash without modification.

The injectivity theorem concerns the framed hash inputs. Equality
of 512-bit outputs does not imply equality of their inputs.
-/

namespace Cryptix.CertiAkita.Shallow.ShellMessage

open Cryptix.CertiBlake2b
open Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired

abbrev Level (p : Plan) := Fin p.levels.length
abbrev Site (p : Plan) := Level p × Digest64
abbrev Index := Fin (2^64)
abbrev Scalar (p : Plan) (M : Type) := (M ⊕ Site p) × Index

/-- A label may carry arbitrary structured data. Its encoding must
determine that data jointly with its level and public statement. -/
structure Codec (p : Plan) (M : Type) where
  level : M → Level p
  statement : M → Public.Statement
  prefixBytes : M → ByteArray
  unique : ∀ m n, level m = level n → statement m = statement n →
    prefixBytes m = prefixBytes n → m = n

variable {M : Type} (p : Plan)

def ofInjective (level : M → Level p) (statement : M → Public.Statement)
    (encode : M → ByteArray) (inj : ∀ m n, encode m = encode n → m = n) :
    Codec p M :=
  ⟨level,statement,encode,fun m n _ _ => inj m n⟩

def personal := "Ix-Akita-Q2-SP01".toUTF8

theorem domains : personal.size = 16 ∧
    [personal,Shallow.personal,Public.freshDomain,Paired.personal,FirstFold.personal,
      Work.freshPersonal,OuterAir.personal,OuterGkr.V2.personal,commitDomain,
      OuterRound.personal,OuterGkr.rootDomain,OuterGkr.mixDomain,
      OuterGkr.lowDomain,OuterGkr.highDomain].Nodup := by decide +kernel

theorem separate : personal ≠ Shallow.personal := by decide +kernel

variable (codec : Codec p M)

def parentInput (m : M) (j : Index) :=
  (Shallow.header p (codec.level m,j,.zero)).toBytes ++
    (Public.scopeBytes (codec.statement m) ++ codec.prefixBytes m)

theorem parent_size (m : M) (j : Index) :
    (parentInput p codec m j).size = 384 + (codec.prefixBytes m).size := by
  rw [parentInput,ByteArray.size_append,Digest64.toBytes_size,ByteArray.size_append,
    Public.scope_size]
  omega

theorem parent_plan {N : Type} {r : Plan} {other : Codec r N} {m : M} {n : N} {i j : Index}
    (eq : parentInput p codec m i = parentInput r other n j) : p = r := by
  unfold parentInput at eq
  have head := ByteArray.append_inj_left eq
    (by rw [Digest64.toBytes_size,Digest64.toBytes_size])
  exact Shallow.input_plan (x := (codec.level m,i,.zero)) (y := (other.level n,j,.zero))
    (congrArg (· ++ Digest64.zero.toBytes) head)

theorem parent_injective {m n : M} {i j : Index}
    (eq : parentInput p codec m i = parentInput p codec n j) : m = n ∧ i = j := by
  unfold parentInput at eq
  have head := ByteArray.append_inj_left eq
    (by rw [Digest64.toBytes_size,Digest64.toBytes_size])
  have key := Shallow.input_injective p (x := (codec.level m,i,.zero)) (y := (codec.level n,j,.zero))
    (congrArg (· ++ Digest64.zero.toBytes) head)
  rw [head,ByteArray.append_right_inj] at eq
  have scope := ByteArray.append_inj_left eq (by rw [Public.scope_size,Public.scope_size])
  rw [scope,ByteArray.append_right_inj] at eq
  exact ⟨codec.unique m n (Prod.mk.inj key).1 (Public.scope_injective scope) eq,
    (Prod.mk.inj (Prod.mk.inj key).2).1⟩

def framed : Scalar p M → ByteArray × ByteArray
  | (.inl m,j) => (personal,parentInput p codec m j)
  | (.inr v,j) => (Shallow.personal,Shallow.input p (v.1,j,v.2))

theorem domain_size (k : Scalar p M) : (framed p codec k).1.size = 16 := by
  rcases k with ⟨_|_,j⟩
  · exact domains.1
  · exact Shallow.domain.1

theorem framed_injective {x y : Scalar p M} (eq : framed p codec x = framed p codec y) : x = y := by
  rcases x with ⟨m|⟨l,d⟩,i⟩ <;> rcases y with ⟨n|⟨r,e⟩,j⟩
  · obtain ⟨rfl,rfl⟩ := parent_injective p codec (Prod.mk.inj eq).2
    rfl
  · exact False.elim (separate (Prod.mk.inj eq).1)
  · exact False.elim (separate (Prod.mk.inj eq).1.symm)
  · have key := Shallow.input_injective p (x := (l,i,d)) (y := (r,j,e)) (Prod.mk.inj eq).2
    cases key
    rfl

theorem bytes_injective {x y : Scalar p M}
    (eq : (framed p codec x).1 ++ (framed p codec x).2 =
      (framed p codec y).1 ++ (framed p codec y).2) : x = y := by
  have dom := ByteArray.append_inj_left eq (by rw [domain_size,domain_size])
  rw [dom,ByteArray.append_right_inj] at eq
  exact framed_injective p codec (Prod.ext dom eq)

def concrete (k : Scalar p M) :=
  hashWithPersonal (framed p codec k).1 (framed p codec k).2

def link (m : M) := concrete p codec (.inl m,0)

theorem concrete_parent (m : M) (j : Index) :
    concrete p codec (.inl m,j) = hashWithPersonal personal (parentInput p codec m j) := rfl

theorem concrete_child (v : Site p) (j : Index) :
    concrete p codec (.inr v,j) = Shallow.blake p (v.1,j,v.2) := rfl

theorem link_eq (m : M) :
    link p codec m = hashWithPersonal personal (parentInput p codec m 0) := rfl

end Cryptix.CertiAkita.Shallow.ShellMessage
