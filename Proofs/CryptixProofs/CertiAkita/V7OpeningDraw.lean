import CryptixProofs.CertiAkita.V7PhysicalFirst
import CryptixProofs.CertiAkita.V7PhysicalWindowReplay
import CryptixProofs.CertiAkita.ResponseEquivDigest
import CryptixProofs.CertiAkita.V7Fair

/-!
# The first stage-1 field draw from the physical counter stream

The initial full absorption sets round one and counter zero. At that
address, a successful draw is subuniform on the modeled field for a
uniform stream. The rate statement counts only successes satisfying
the specified predicate. The rejection case is retained explicitly.
-/

namespace Cryptix.CertiAkita.V7.OpeningDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Program
open Cryptix.CertiBlake2b.P3Bridge
open Physical (Hash Sys firstProgram firstInput nextKey window)
open V7Duplex (Attempt)

abbrev Stream := Fin (2^64) → Cryptix.CertiBlake2b.Digest64

def stream (H : Hash) (d : Digest64) : Stream :=
  fun i => ofP3Digest (H (.squeeze 1 d i.val.toUInt64))

def lane (i : Fin 41) : Fin (2^64) := Fin.castLE (by decide) i

def short (v : Stream) : Fin 41 → Digest64 :=
  fun i => toP3Digest (v (lane i))

def read41 (v : Fin 41 → Digest64) : Option Fp5Model :=
  (V7Sample.ext 64 (Physical.gather 0 v)).map GoldilocksExt5.toModel

def read (v : Stream) := read41 (short v)

theorem short_balanced : Balanced short := by
  have addr : Function.Injective lane := Fin.castLE_injective (by decide : 41 ≤ 2^64)
  exact (Balanced.of_equiv Qrom.ResponseEquiv.digest).postcomp.comp
    (Balanced.precomp_injective addr)

theorem point41 (x : Fp5Model) :
    avg (fun v => if read41 v = some x then (1:ℝ) else 0) =
      (1 - V7Sample.exhaust64)^5 / (Fintype.card Fp5Model : ℝ) := by
  let test (t : V7Sample.Tape 320) :=
    if (V7Sample.ext 64 t).map GoldilocksExt5.toModel = some x then (1:ℝ) else 0
  exact (Physical.gather_average 0 test).trans ((V7Sample.words_average 40 test).symm.trans
    (V7Sample.extModel_mass x))

theorem subuniform41 : Fair.Subuniform read41 := by
  apply Fair.of_avg
  intro x
  rw [point41,← V7Sample.extModel_mass]
  exact V7Sample.extModel_le x

theorem subuniform : Fair.Subuniform read :=
  subuniform41.precomp short_balanced

variable {P : Fp5Model → Prop} {ε : ℝ}

theorem rate41 (h : FractionLE P ε) :
    FractionLE (fun v => ∃ z, read41 v = some z ∧ P z) ε :=
  subuniform41.transfer h

theorem rate (h : FractionLE P ε) :
    FractionLE (fun v => ∃ z, read v = some z ∧ P z) ε :=
  subuniform.transfer h

variable (H : Hash) (sys : Sys) (vk : Digest64) (a : Attempt)

theorem window_eq (d : Digest64) :
    Physical.gather 0 (short (stream H d)) = window H 1 d 0 0 := by
  unfold window
  apply congrArg (Physical.gather 0)
  funext i
  rw [short,stream,toP3Digest_ofP3Digest,UInt64.zero_add]
  rfl

theorem cursor :
    Physical.Cursor H 1 (H (nextKey H sys vk a)) 0 0
      ((Physical.flush (firstInput H sys vk a).inner).run H) := by
  have full := beq_false_of_ne (Physical.first_nonempty H vk sys a)
  have round := (Physical.first_data H vk sys a).2.2.1
  rw [Physical.flush,full,ite_eq_right (by decide),run_queryBind,run_pure,
    Physical.nextKey_eq,round,UInt64.zero_add]
  exact ⟨rfl,rfl,rfl,.inl ⟨Nat.zero_le 8,rfl,rfl⟩⟩

theorem tape :
    Physical.input H 320 (firstInput H sys vk a).inner =
      window H 1 (H (nextKey H sys vk a)) 0 0 := by
  funext k
  rw [Physical.input,←Physical.raw_flush H k.val,(cursor H sys vk a).word_eq,
    Physical.window_word]
  rfl

theorem ext_eq :
    V7Sample.ext 64 (window H 1 (H (nextKey H sys vk a)) 0 0) =
      if ((firstProgram sys vk a).run H).2.ok then some ((firstProgram sys vk a).run H).1
      else none := by
  rw [←tape,←Physical.extension_input,firstProgram,run_bind,Physical.staged_eq,
    run_bind,run_pure]
  generalize (Physical.extensionCall (firstInput H sys vk a).inner).run H = p
  rcases p with ⟨c,_|v⟩ <;> rfl

theorem read_eq :
    read (stream H (H (nextKey H sys vk a))) =
      if ((firstProgram sys vk a).run H).2.ok then
        some ((firstProgram sys vk a).run H).1.toModel else none := by
  rw [read,read41,window_eq,ext_eq]
  split <;> rfl

theorem success (ok : ((firstProgram sys vk a).run H).2.ok = true) :
    read (stream H (H (nextKey H sys vk a))) = some ((firstProgram sys vk a).run H).1.toModel := by
  rw [read_eq,ite_eq_left ok]

theorem success_iff (x : Fp5Model) :
    read (stream H (H (nextKey H sys vk a))) = some x ↔
      ((firstProgram sys vk a).run H).2.ok = true ∧
      ((firstProgram sys vk a).run H).1.toModel = x := by
  rw [read_eq]
  split <;> simp_all

theorem failure_iff :
    read (stream H (H (nextKey H sys vk a))) = none ↔
      ((firstProgram sys vk a).run H).2.ok = false := by
  rw [read_eq]
  split <;> simp_all

/-- Direct specialization at the executable v7 batch challenger. -/
theorem concrete_eq :
    let z := V7Duplex.zDraw Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger
      (V7Duplex.start sys vk) sys a
    read (stream Physical.concrete (Physical.concrete (Physical.firstKey sys vk a))) =
      if z.2.ok then some z.1.toModel else none := by
  rw [Physical.firstKey,read_eq,Physical.first_draw]

end Cryptix.CertiAkita.V7.OpeningDraw
