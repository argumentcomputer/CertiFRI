import CryptixProofs.CertiAkita.DirectExtractRepeatTranscript
import CryptixProofs.CertiAkita.DirectTailLanes

/-!
# Exact neighbor coordinates for the third signed tape

Each retained block supplies one physical PLane03 query at the
given seed. Replacing one answer leaves all other addresses intact,
including the PFold03 query that supplied that seed.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within exposure)
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_zero)
open Qrom (Prover probability xor)
open scoped Classical

abbrev width (a : Profile) := Direct.Tail.blocks a
abbrev Index (a : Profile) := Fin (width a)
abbrev Delays (a : Profile) (R : ℕ) := Shallow.ShellAdvantage.Shared.Delays (width a) R
abbrev Replies (W : Type) (a : Profile) := Index a → Digest64 × W

theorem width_exact : width .a26 = 45 ∧ width .a27 = 45 ∧ width .c30 = 69 := by
  decide +kernel

theorem live_width (a : Profile) : 0 < width a ∧ width a ≤ 69 := by
  cases a <;> decide +kernel

variable {a : Profile}

def addr (d : Digest64) (i : Index a) : Space := Direct.Tail.laneAddress d i.val

def replace (H : Hash) (d : Digest64) (i : Index a) (y : Digest64) : Hash :=
  Function.update H (addr d i) y

theorem addr_unique {a b : Profile} {d e : Digest64} {i : Index a} {j : Index b}
    (eq : addr d i = addr e j) : d = e ∧ i.val = j.val :=
  Direct.Tail.laneAddress_injective (i.isLt.trans (Direct.Tail.lane_index_limit a))
    (j.isLt.trans (Direct.Tail.lane_index_limit b)) eq

theorem addr_injective (a : Profile) (d : Digest64) :
    Function.Injective (addr (a:=a) d) :=
  fun _ _ eq => Fin.ext (addr_unique eq).2

theorem replace_at (H : Hash) (d : Digest64) (i : Index a) (y : Digest64) :
    replace H d i y (addr d i) = y := Function.update_self ..

theorem replace_off (H : Hash) (d : Digest64) (i : Index a) (y : Digest64)
    {z : Space} (other : z ≠ addr d i) : replace H d i y z = H z :=
  Function.update_of_ne other _ _

theorem untouched (H : Hash) (d : Digest64) (i j : Index a) (diff : j ≠ i) (y : Digest64) :
    replace H d i y (addr d j) = H (addr d j) :=
  replace_off H d i y (fun eq => diff (addr_injective a d eq))

theorem seed_preserved (H : Hash) (d : Digest64) (i : Index a) (y : Digest64)
    (h : Direct.Tail.Header) :
    Direct.Tail.seedFrom (replace H d i y) h = Direct.Tail.seedFrom H h := by
  unfold Direct.Tail.seedFrom
  split
  · exact replace_off H d i y (Direct.Tail.seed_ne_lane _ _ _ _)
  · rfl

theorem changed_tape (H : Hash) (d : Digest64) (h : Direct.Tail.Header)
    (seed : Direct.Tail.seedFrom H h = d) (i : Index h.a) (y : Digest64) :
    Direct.Tail.tape (replace H d i y) h i.val = QuadShell.draw y := by
  rw [Direct.Tail.tape,seed_preserved,seed]
  exact congrArg QuadShell.draw (replace_at H d i y)

theorem untouched_tape (H : Hash) (d : Digest64) (h : Direct.Tail.Header)
    (seed : Direct.Tail.seedFrom H h = d) (i j : Index h.a) (diff : j ≠ i) (y : Digest64) :
    Direct.Tail.tape (replace H d i y) h j.val = Direct.Tail.tape H h j.val := by
  rw [Direct.Tail.tape,Direct.Tail.tape,seed_preserved,seed]
  exact congrArg QuadShell.draw (untouched H d i j diff y)

end Cryptix.CertiAkita.Direct.Fork.Tail
