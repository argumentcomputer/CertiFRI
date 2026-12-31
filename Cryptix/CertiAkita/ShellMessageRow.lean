import Cryptix.CertiAkita.ShellMessageKey
import Cryptix.CertiAkita.ShellRow

/-!
# A packed row comparison under a hashed parent message

The packet chooses a complete message. Its level, public statement
and prefix bytes determine the parent input. Both packed block tables
and their common width are fixed as functions of that message before
the oracle is supplied. Parent lane zero links to the child calls.
The two matrix rows share the same cached challenge vectors.
-/

namespace Cryptix.CertiAkita.Shallow.ShellMessageRow

open Fp128 Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)

structure Row (profile : Profile) where
  n : Nat
  fits : n ≤ 2^64
  left : Vector (Vector F profile.d) n
  right : Vector (Vector F profile.d) n

namespace Row

variable {profile : Profile} (r : Row profile)

def x (i : Fin r.n) : Poly q profile.d := (r.left.get i).get
def y (i : Fin r.n) : Poly q profile.d := (r.right.get i).get

def compare (ds : Fin r.n → Digest64) : Bool :=
  let cache := Vector.ofFn fun i => draw profile (ds i)
  let c := fun i => (cache.get i).get
  ShellRow.different r.x r.y && (ShellRow.pack c r.x == ShellRow.pack c r.y)

theorem compare_eq (ds : Fin r.n → Digest64) :
    r.compare ds = (ShellRow.different r.x r.y &&
      (ShellRow.fold profile ds r.x == ShellRow.fold profile ds r.y)) := rfl

theorem compare_iff (ds : Fin r.n → Digest64) :
    r.compare ds = true ↔
      ShellRow.fold profile ds r.x = ShellRow.fold profile ds r.y ∧ r.x ≠ r.y := by
  rw [compare_eq,Bool.and_eq_true,ShellRow.different_iff,beq_iff_eq,and_comm]

theorem positive {ds : Fin r.n → Digest64} (ok : r.compare ds = true) : 0 < r.n := by
  apply Classical.byContradiction
  intro no
  have ne := ((r.compare_iff ds).mp ok).2
  exact ne (funext fun i => False.elim (no (Nat.zero_lt_of_lt i.isLt)))

end Row

variable {M W : Type} (p : Plan) (codec : ShellMessage.Codec p M)

abbrev Rows := (m : M) → Row (p.levels.get (codec.level m))

variable (rows : Rows p codec)

def lane (m : M) (link : Digest64) (j : Fin (rows m).n) : ShellMessage.Scalar p M :=
  (.inr (codec.level m,link),Fin.castLE (rows m).fits j)

def evaluate (m : M) (H : ShellMessage.Scalar p M → Digest64) :=
  let link := H (.inl m,0)
  (rows m).compare fun j => H (lane p codec rows m link j)

def native (m : M) := evaluate p codec rows m (ShellMessage.concrete p codec)

def verify (choose : W → M) (w : W) := native p codec rows (choose w)

attribute [local irreducible] ShellMessage.concrete Shallow.blake ShellRow.packDraws

theorem native_eq (m : M) :
    native p codec rows m =
      ShellRow.collision p (codec.level m) (ShellMessage.link p codec m)
        (rows m).fits (rows m).x (rows m).y := by
  unfold native evaluate
  dsimp only
  rw [Row.compare_eq,ShellRow.collision]
  simp only [lane,ShellMessage.concrete_child]
  rfl

end Cryptix.CertiAkita.Shallow.ShellMessageRow
