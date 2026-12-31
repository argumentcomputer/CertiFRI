import CryptixProofs.CertiAkita.V7DuplexWindows
import CryptixProofs.CertiAkita.V7DuplexBits
import CryptixProofs.CertiAkita.V7Bank

/-!
# Exact v7 squeeze-bank permutation

Separate the first digest from the consecutive squeeze blocks. Unpack
the latter into words and give the rejection sampler its own consumed
prefix at each step. Only *unused* words complete the logical windows.
The result has exactly the shape consumed by `V7.Pool.raw`. It is a
permutation for each fixed requested field count, including zero.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Duplex.Pack

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.HonestRunOracle
open Cryptix.CertiWHIR.Hop3Air
open V7Sample

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec.Stark
open scoped Classical

variable (p : FriParams) (n : ℕ)

abbrev bitCount := V7.Tape.groups p * 8
abbrev tailSize := V7.Tape.lanes (V7.Tape.groups p)

def separate : V7.Pool.Blocks p ≃ Digest64 × V7Sample.Blocks (tailSize p) :=
  (Fin.consEquiv (fun _ : Fin (tailSize p + 1) => Digest64)).symm

theorem size_eq : tailSize p * 8 = bitCount p + 320*32 := by
  unfold tailSize bitCount V7.Tape.lanes
  omega

def reorder : Equiv.Perm (V7Sample.Blocks (tailSize p)) :=
  (unpack (tailSize p)).trans ((resize (size_eq p)).trans
    ((collect (bitCount p) 32 n).trans
      ((Equiv.prodCongr (Equiv.piCongrRight fun _ : Fin 32 => (unpack 40).symm)
        (Equiv.refl (Tape (bitCount p)))).trans (V7.Tape.split (V7.Tape.groups p)).symm)))

def repack : Equiv.Perm (V7.Pool.Blocks p) :=
  (separate p).trans ((Equiv.prodCongr (Equiv.refl _) (reorder p n)).trans (separate p).symm)

def actual (d : Digest64) (c : State) : V7.Pool.Blocks p :=
  (separate p).symm (d,physical (tailSize p) c.inner)

def bank (d : Digest64) (c : State) := repack p n (actual p d c)

def coins (d : Digest64) (c : State) : Answer (p.numQueries+1) :=
  (V7.Pool.raw p (bank p n d c)).2

attribute [local irreducible] collect reorder

theorem parts (ds : V7.Pool.Blocks p) :
    separate p (repack p n ds) = (ds 0, reorder p n (separate p ds).2) := by
  rw [repack, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem digest (ds : V7.Pool.Blocks p) : (V7.Pool.raw p (repack p n ds)).1 = ds 0 :=
  congrArg Prod.fst (parts p n ds)

variable {c : State}

theorem split (d : Digest64) (boundary : Boundary c.inner) :
    V7.Pool.split p (bank p n d c) =
      let r := readout (bitCount p) 32 n c
      (fun i => (unpack 40).symm (r.1 i), r.2) := by
  change V7.Tape.split (V7.Tape.groups p) (separate p (repack p n (actual p d c))).2 = _
  rw [parts,actual,Equiv.apply_symm_apply]
  rw [reorder]
  dsimp only [Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  have words_eq : unpack (tailSize p) (physical (tailSize p) c.inner) =
      stream (tailSize p * 8) c.inner := physical_words boundary _
  rw [words_eq,resize_stream]
  rfl

/-- Equalities hold even at the first rejected field. No fresh
block is needed at a field boundary that falls inside a block. -/
theorem window_value (d : Digest64) (boundary : Boundary c.inner)
    {i : Fin 32} (active : i.val < n) (live : (step c i.val).ok = true) :
    extModel ((V7.Pool.split p (bank p n d c)).1 i) = field (step c i.val) := by
  rw [split p n d boundary]
  dsimp only
  rw [extModel, show words = ⇑(unpack 40) from rfl, Equiv.apply_symm_apply]
  exact field_read _ _ _ _ _ active live

theorem bit_value (d : Digest64) (boundary : Boundary c.inner)
    (fit : n ≤ 32) (live : (step c n).ok = true)
    {i b : ℕ} (slot : i < p.numQueries+1) (width : b ≤ 32) :
    (coins p n d c).bits i b = (wordAt i (step c n).inner).toNat % 2^b := by
  rw [UTensorAns.bits_of_lt _ slot]
  change (V7.Pool.bit p (bank p n d c) ⟨i,slot⟩).val % 2^b = _
  rw [V7.Pool.bit, split p n d boundary]
  dsimp only
  rw [bit_read _ _ _ _ fit live, pad_mod _ width]
  rfl

/-- Exact transport of any statistic of the simulated raw answer from
one fresh contiguous bank, including the held-out digest. -/
theorem average (test : Digest64 × Answer (p.numQueries+1) → ℝ) :
    Program.avg (fun ds => test (V7.Pool.raw p (repack p n ds))) =
      Program.avg (fun ds => test (V7.Pool.raw p ds)) := by
  unfold Program.avg
  exact congrArg (· / (Fintype.card (V7.Pool.Blocks p) : ℝ))
    (Equiv.sum_comp (repack p n) (fun ds => test (V7.Pool.raw p ds)))

/-- In particular, the existing rejection bound applies under this
permutation. This is a rate for a fresh bank, with no linked-state
independence or computational cost assumption. -/
theorem rate :
    FractionLE (fun ds => V7.Pool.lost p (repack p n ds)) (160 / (2:ℝ)^2048) :=
  (V7.Pool.rate p).comap (Balanced.of_equiv (repack p n))

end Cryptix.CertiAkita.V7Duplex.Pack
