import CryptixProofs.CertiAkita.ShellTrace
import CryptixProofs.CertiAkita.DatabaseProgress

/-!
# Binding a shell comparison to its preceding message

A parent label identifies the complete message, including the selected
level. Its first digest is the link used to request the shell lanes.
The unused parent lanes remain available to quantum queries. One
database stores both kinds of calls. A conflict requires two distinct
parents of the same child, or a recorded parent and a marked child.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellLink

abbrev Level (p : Plan) := Fin p.levels.length
abbrev X (p : Plan) (M : Type) := M ⊕ Site p
abbrev DB (p : Plan) (M : Type) := X p M → Option Stream
abbrev Scalar (p : Plan) (M : Type) := X p M × Fin (2^64)

variable {M : Type} (p : Plan) (level : M → Level p)
  (test : M → Stream → Prop)

def child (m : M) (u : Stream) : Site p := (level m, u 0)

def clash (D : DB p M) :=
  ∃ m n u v, m ≠ n ∧ D (.inl m) = some u ∧ D (.inl n) = some v ∧
    child p level m u = child p level n v

def marked (D : DB p M) :=
  ∃ m u v, D (.inl m) = some u ∧ D (.inr (child p level m u)) = some v ∧ test m v

def bad (D : DB p M) := clash p level D ∨ marked p level test D

end Cryptix.CertiAkita.Shallow.ShellLink
