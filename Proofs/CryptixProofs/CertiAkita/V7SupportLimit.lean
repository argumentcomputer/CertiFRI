import CryptixProofs.CertiAkita.V7SupportIndex

/-!
# Size of the single-digest address space

Even after removing digest-heavy chunks, any supported key can carry
a full list of quintic extension values. Counting just those addresses
gives a lower bound on the width of every injective format.
-/

namespace Cryptix.CertiAkita.V7.Support

open Meter (Word)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Exec.Stark (maxWidthBound)
open Cryptix.CertiFRI.Stark (BatchBounds)

private def body {n : ℕ} (f : Fin n → Fp5Model) : List Index.Obs :=
  List.ofFn fun i => .ext (V7Sample.model.symm (f i))

private theorem no_digest {n : ℕ} (f : Fin n → Fp5Model) :
    digestsIn (body f) = [] := by
  rw [digestsIn,List.filterMap_eq_nil_iff]
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  rfl

variable (sys : System5) (b : BatchBounds)

def extensionKey (f : Fin (V7.Sponge.chunks sys b) → Fp5Model) : Small sys b :=
  ⟨(⟨.chal 0 default (.squeeze (body f)),⟨by rw [Index.steps];omega,List.length_ofFn.le⟩⟩,0),
    by change (digestsIn (body f)).length ≤ 1;rw [no_digest];decide⟩

theorem extensionKey_inj : Function.Injective (extensionKey sys b) := by
  intro a d eq
  have h := congrArg (fun p => p.val.1.val) eq
  dsimp only [extensionKey] at h
  injection h with _ _ message
  injection message with data
  have same := List.ofFn_injective data
  funext i
  exact V7Sample.model.symm.injective (Observation.ext.inj (congrFun same i))

theorem lower_bound {n : ℕ} (port : Small sys b ↪ Word n) :
    319 * V7.Sponge.chunks sys b ≤ n := by
  have h := Fintype.card_le_of_injective (port ∘ extensionKey sys b)
    (port.injective.comp (extensionKey_inj sys b))
  rw [Fintype.card_fun,Fintype.card_fin,Fp5Model.card_fp5Model,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool] at h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (show 2^319 ≤ Goldilocks.order^5 by decide +kernel) _).trans h

theorem dynamic_min (nc : sys.circuits.size = 62) (nw : maxWidthBound sys 5 = 1264)
    (lfp : sys.fri.logFinalPolyLen = 8) {n : ℕ} (port : Small sys Index.dynamicBounds ↪ Word n) :
    275292853 ≤ n := by
  have h := lower_bound sys Index.dynamicBounds port
  rwa [Index.dynamic_chunks sys nc nw lfp] at h

theorem reduced (nc : sys.circuits.size = 62) (nw : maxWidthBound sys 5 = 1264)
    (nq : sys.fri.numQueries = 187) (arity : sys.fri.maxLogArity ≤ 4)
    (lfp : sys.fri.logFinalPolyLen = 8) :
    width sys Index.dynamicBounds + 167418966 = Index.width sys Index.dynamicBounds := by
  rw [dynamic_width sys nc nw nq arity lfp,Index.dynamic_width sys nc nw nq arity lfp]

end Cryptix.CertiAkita.V7.Support
