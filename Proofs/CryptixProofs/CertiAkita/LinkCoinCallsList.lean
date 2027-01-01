import CryptixProofs.CertiAkita.LinkCoinFields
import CryptixProofs.CertiAkita.LinkCoinSignStream

/-!
# Reachable digest inputs for a single accepted link transcript

The list includes every rejection trial at each live sampler, even
when the sampler stops early. Ordering here groups related addresses.
It does not specify the order in which a prover or verifier must
compute the hashes. Repeated requests are collapsed in the support.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin.Calls

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space Seed Bind Message place toDigest)
open LinkPath (Hash)
open LinkWire (Transcript)

abbrev Receipt (H : Hash) (nv : ℕ) (ctx : ByteArray) (root : P3.Digest64)
    (air wire : ByteArray) (t : Transcript) :=
  LinkGame.Receipt (H ∘ place) nv ctx root air wire t (fields H)

def state (H : Hash) (wire : ByteArray) (initial : Digest64) :=
  LinkGame.stateAt (H ∘ place) wire initial

def message (H : Hash) (wire : ByteArray) (initial : Digest64) (i : ℕ) : Message :=
  ⟨state H wire initial i,Fin.ofNat 32 i,(LinkGame.coeffs wire i).1,(LinkGame.coeffs wire i).2⟩

def drawPlace (d : Digest64) (trial : Fin 16) := place (.inr (((),d),trial))

def round (H : Hash) (wire : ByteArray) (initial : Digest64) (i : ℕ) : List Space :=
  parent (.step (message H wire initial i)) ::
    List.ofFn (drawPlace (state H wire initial (i+1)))

def signPair (d : Digest64) (i : ℕ) : List Space :=
  let axis := Fin.ofNat 65536 i
  List.ofFn (fun b : Fin 2 => signPlace d (signIndex false axis b)) ++
    List.ofFn (fun b : Fin 2 => signPlace d (signIndex true axis b))

def short (H : Hash) (wire : ByteArray) (nv : ℕ) (seed initial : Digest64) : List Space :=
  List.ofFn (goldPlace seed) ++
    (List.ofFn (postPlace initial) ++
      ((List.range (2^(nv/2))).flatMap (signPair seed) ++
        (List.range nv).flatMap (round H wire initial)))

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
  {t : Transcript} (h : Receipt H nv ctx root air wire t)

def startKey : Seed := ⟨ctx,toDigest root,air,⟨t.nonce,h.work⟩,h.ctxSize,h.airBound⟩

def bindKey : Bind := ⟨toDigest t.seed,wire.extract 4 LinkWire.roundsStart,h.bindSize⟩

def all : List Space :=
  parent (.start (startKey h)) :: parent (.bind (bindKey h)) ::
    sessionPlace root t.finalState ::
      short H wire nv (toDigest t.seed) (toDigest t.state0)

def support := (all h).toFinset

private theorem uniform_length {A : Type} (l : List A) (f : A → List Space) (n : ℕ)
    (len : ∀ a, (f a).length = n) : (l.flatMap f).length = n*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,len,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem short_length (H : Hash) (wire : ByteArray) (nv : ℕ) (seed initial : Digest64) :
    (short H wire nv seed initial).length = 128 + 4*2^(nv/2) + 17*nv := by
  have signs (i : ℕ) : (signPair seed i).length = 4 := by
    simp [signPair]
  have roundSize (i : ℕ) : (round H wire initial i).length = 17 := by
    simp [round]
  rw [short,List.length_append,List.length_append,List.length_append,
    List.length_ofFn,List.length_ofFn,uniform_length _ _ _ signs,
    uniform_length _ _ _ roundSize,List.length_range,List.length_range]
  omega

theorem length (h : Receipt H nv ctx root air wire t) :
    (all h).length = 131 + 4*2^(nv/2) + 17*nv := by
  rw [all,List.length_cons,List.length_cons,List.length_cons,short_length]
  omega

theorem card_le (h : Receipt H nv ctx root air wire t) :
    (support h).card ≤ 131 + 4*2^(nv/2) + 17*nv :=
  (List.toFinset_card_le _).trans_eq (length h)

end Cryptix.CertiAkita.LinkCoin.Calls
