import Cryptix.CertiAkita.ShellMatrixBytes

/-!
# Sequential folded comparisons on complete messages

The pair of resolved tables is fixed at each message. Each nonterminal
checks a transition to the next pair, and the last level compares all
folded output cells. The transition may depend on the current digests.
The soundness proof will require that equal successor tables imply
equal folded outputs at the current level.
-/

namespace Cryptix.CertiAkita.Shallow.ShellPath

open Fp128.UnitShell ShellMessageMatrix
open Cryptix.CertiBlake2b (Digest64)

variable {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (tables : Family p codec)

abbrev Digests (m : M) := Recover.Digests (tables m).count

def draws (m : M) (H : ShellMessage.Scalar p M → Digest64) : Digests p codec tables m :=
  let parent := H (.inl m,0)
  Vector.ofFn fun j => H (address p codec tables m parent j)

abbrev Edge := (m : M) → Digests p codec tables m → M → Bool

variable (edge : Edge p codec tables) (H : ShellMessage.Scalar p M → Digest64)

def loop : M → List M → Bool
  | m, [] => Bytes.equal (tables m) (draws p codec tables m H)
  | m, z :: zs =>
    edge m (draws p codec tables m H) z && loop z zs

def replay : List M → Bool
  | [] => false
  | m :: ms => loop p codec tables edge H m ms

def native (ms : List M) := replay p codec tables edge (ShellMessage.concrete p codec) ms

def Valid : M → List M → Prop
  | _, [] => True
  | m, z :: zs => edge m (draws p codec tables m H) z = true ∧ Valid z zs

def Reflects := ∀ m ds z, edge m ds z = true → (tables z).lhs = (tables z).rhs →
  Bytes.equal (tables m) ds = true

def Preserves := ∀ m ds z, edge m ds z = true → Bytes.equal (tables m) ds = true →
  (tables z).lhs = (tables z).rhs

def Same (m : M) := (tables m).lhs = (tables m).rhs

theorem equal (m : M) (ds : Digests p codec tables m) (same : Same p codec tables m) :
    Bytes.equal (tables m) ds = true := by
  unfold Same at same
  rw [Bytes.equal,same,beq_self_eq_true]

theorem valid (m : M) (ms : List M) (ok : loop p codec tables edge H m ms = true) :
    Valid p codec tables edge H m ms := by
  induction ms generalizing m with
  | nil => rw [Valid]; trivial
  | cons z zs ih =>
    rw [loop,Bool.and_eq_true] at ok
    rw [Valid]
    exact ⟨ok.1,ih z ok.2⟩

theorem complete (forward : Preserves p codec tables edge)
    (m : M) (ms : List M) (links : Valid p codec tables edge H m ms)
    (same : Same p codec tables m) :
    loop p codec tables edge H m ms = true := by
  induction ms generalizing m with
  | nil => exact equal p codec tables m _ same
  | cons z zs ih =>
    rw [Valid] at links
    rw [loop,Bool.and_eq_true]
    exact ⟨links.1,ih z links.2 (forward m _ z links.1 (equal p codec tables m _ same))⟩

end Cryptix.CertiAkita.Shallow.ShellPath
