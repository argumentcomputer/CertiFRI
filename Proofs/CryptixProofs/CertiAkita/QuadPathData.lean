import CryptixProofs.CertiAkita.QuadPathSpace
import CryptixProofs.CertiAkita.LinkMask

/-!
# Paths of the quadratic link

The body includes the two extension coefficients and the work nonce.
Both it and the binding payload are fixed before the corresponding
draw. Changing any draw row leaves the hash path unchanged.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Seed)
open Qrom.Chain (Steps copied book overlay Color Frozen)

abbrev Full := Qrom.Chain.Oracle Key 0
abbrev Row := Qrom.Chain.Row 0

structure Input where
  seed : Seed
  reports : ByteArray
  size : reports.size = 17908
  bodies : ℕ → {b : ByteArray // b.size = 68}

variable (p : Input)

def beginKey (d : Digest64) := Key.start { p.seed with root := d }
def binding (d : Digest64) := Key.bind ⟨d,p.reports,p.size⟩

/-- Only indices strictly below 32 are examined. -/
def message (i : ℕ) (d : Digest64) : Message :=
  ⟨d,Fin.ofNat 32 i,(p.bodies i).1,(p.bodies i).2⟩

def advance (i : ℕ) (d : Digest64) := Key.step (message p i d)

def steps : ℕ → Steps Key
  | 0 => [beginKey p,binding p]
  | i+1 => steps i ++ [advance p i]

theorem steps_size (i : ℕ) : (steps p i).length = i+2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [steps,List.length_append,ih]; simp

theorem layout (i : ℕ) : copied Key.prev (steps p i) := by
  induction i with
  | zero =>
    intro f hf d
    simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl <;> rfl
  | succ i ih =>
    intro f hf d
    rcases List.mem_append.mp hf with prior | last
    · exact ih f prior d
    · obtain rfl := List.mem_singleton.mp last
      rfl

variable (H : Full)

def seedHash := H (.inl (.start p.seed))

def state : ℕ → Digest64
  | 0 => H (.inl (binding p (seedHash p H)))
  | j+1 => H (.inl (advance p j (state j)))

def keys : ℕ → List Key
  | 0 => [binding p (seedHash p H),.start p.seed]
  | j+1 => advance p j (state p H j) :: keys j

private theorem snoc (fs : Steps Key) (f : Digest64 → Key) (ms : List Key) (d : Digest64) :
    book H (fs ++ [f]) ms d =
      let a := book H fs ms d
      (f a.2 :: a.1,H (.inl (f a.2))) := by
  induction fs generalizing ms d with
  | nil => rfl
  | cons g gs ih => rw [List.cons_append,book,book]; exact ih _ _

theorem path_eq (j : ℕ) :
    book H (steps p j) [] p.seed.root = (keys p H j,state p H j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [steps,snoc,ih]; rfl

theorem overlay_keys (color : Color) (G : Frozen 0) (j : ℕ) :
    keys p (overlay color H G) j = keys p H j ∧
      state p (overlay color H G) j = state p H j := by
  exact Prod.mk.inj ((path_eq p _ j).symm.trans
    ((Qrom.Chain.book_overlay color H G _ _ _).trans (path_eq p H j)))

def prior (j : ℕ) := (List.range j).map fun i => state p H (i+1)

theorem prior_length (j : ℕ) : (prior p H j).length = j := by
  rw [prior,List.length_map,List.length_range]

theorem prior_mem {i j : ℕ} (h : i < j) : state p H (i+1) ∈ prior p H j :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩

theorem prior_overlay (color : Color) (G : Frozen 0) (j : ℕ) :
    prior p (overlay color H G) j = prior p H j := by
  simp only [prior,(overlay_keys p H color G _).2]

end Cryptix.CertiAkita.QuadPath
