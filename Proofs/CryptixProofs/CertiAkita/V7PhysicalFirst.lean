import CryptixProofs.CertiAkita.V7PhysicalSeed
import CryptixProofs.CertiAkita.V7PhysicalBank

/-!
# The first real stage-1 challenge as a physical oracle program

The program starts with the seed, loads the verifying-key digest and
all of the preamble into a single pending buffer, then executes the
actual bounded quintic draw. Even a rejected draw starts with the
three displayed queries. Every later squeeze is part of the same
draw and no new observation is required.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open V7Duplex (Attempt)
open HonestRunOracle
open OracleReplay (trace)

private theorem extension_first :
    ∃ f, V7Sample.extension 64 = Rd.read f := by
  unfold V7Sample.extension
  rw [show (64:ℕ) = 63+1 from rfl,rejRd]
  exact ⟨_,rfl⟩

theorem extension_trace (H : Hash) (c : V7Challenger) :
    ∃ rest, trace H (extensionCall c) = trace H (word c) ++ rest := by
  obtain ⟨f,head⟩ := extension_first
  rw [extensionCall,head,scan,OracleReplay.trace_bind]
  exact ⟨_,rfl⟩

def staged (sys : Sys) (vk : Digest64) (a : Attempt) (c : V7Challenger) : State :=
  V7Duplex.zInput v7BatchChallenger
    (v7BatchChallenger.observeAll ⟨c,true⟩ (header vk)) sys a

def firstProgram (sys : Sys) (vk : Digest64) (a : Attempt) : Comp (GoldilocksExt5 × State) :=
  (seedCall (v7BatchSeedBytes 0 sys.fri)).bind fun c =>
    (extensionCall (staged sys vk a c).inner).bind fun p => .pure (draw p)

variable (H : Hash) (sys : Sys) (vk : Digest64) (a : Attempt)

theorem staged_eq :
    staged sys vk a ((seedCall (v7BatchSeedBytes 0 sys.fri)).run H) = firstInput H sys vk a := by
  rw [staged,firstInput,start,initial,V7Duplex.zInput,V7Duplex.zInput,observations_eq,
    observations_eq]

theorem first_bound : (firstProgram sys vk a).QueryBound 42 :=
  (seedCall_bound _).bind (m := 41) fun _ =>
    (extension_bound _).bind (m := 0) fun _ => queryBound_pure _ _

theorem program_eq : (firstProgram sys vk a).run H =
    V7Duplex.zDraw (challenger H) (start H sys vk) sys a := by
  have live := first_live H vk sys a
  rw [firstProgram,run_bind,staged_eq,run_bind,run_pure,V7Duplex.zDraw]
  change _ = (challenger H).sampleExt (firstInput H sys vk a)
  simp only [challenger,live,Bool.not_true,Bool.false_eq_true,ite_false]

theorem first_draw : (firstProgram sys vk a).run concrete =
    V7Duplex.zDraw v7BatchChallenger (V7Duplex.start sys vk) sys a := by
  rw [program_eq,V7Duplex.zDraw]
  change (challenger concrete).sampleExt (firstInput concrete sys vk a) = _
  rw [extension_sample_eq (first_valid ..),firstInput_eq,V7Duplex.zDraw]

def firstSqueeze (H : Hash) (sys : Sys) (vk : Digest64) (a : Attempt) :=
  Key.squeeze 1 (H (nextKey H sys vk a)) 0

theorem first_word_trace :
    let k := nextKey H sys vk a
    let j := firstSqueeze H sys vk a
    trace H (word (firstInput H sys vk a).inner) = [(k,H k),(j,H j)] := by
  have pending := beq_false_of_ne (first_nonempty H vk sys a)
  have round := (first_data H vk sys a).2.2.1
  rw [word_trace]
  simp only [flush,pending,Bool.false_eq_true,ite_false,run_queryBind,run_pure,
    nextKey_eq,squeezeKey,round,UInt64.zero_add,show (0:ℕ).toUInt64 = 0 from rfl]
  rfl

theorem program_trace :
    let k := initKey (v7BatchSeedBytes 0 sys.fri)
    let r := nextKey H sys vk a
    let j := firstSqueeze H sys vk a
    ∃ rest, trace H (firstProgram sys vk a) = (k,H k) :: (r,H r) :: (j,H j) :: rest := by
  obtain ⟨rest,tail⟩ := extension_trace H (firstInput H sys vk a).inner
  rw [first_word_trace] at tail
  refine ⟨rest,?_⟩
  rw [firstProgram,OracleReplay.trace_bind,staged_eq,OracleReplay.trace_bind,tail]
  simp only [seedCall,trace,List.append_nil,List.cons_append,List.nil_append]

theorem first_trace :
    let k := initKey (v7BatchSeedBytes 0 sys.fri)
    let r := firstKey sys vk a
    let j := Key.squeeze 1 (concrete r) 0
    ∃ rest, trace concrete (firstProgram sys vk a) =
      (k,concrete k) :: (r,concrete r) :: (j,concrete j) :: rest :=
  program_trace concrete sys vk a

end Cryptix.CertiAkita.V7.Physical
