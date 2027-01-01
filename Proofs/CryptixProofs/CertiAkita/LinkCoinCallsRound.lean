import CryptixProofs.CertiAkita.LinkCoinCalls

/-!
# Replay stability for the linked quadratic rounds

Agreement is required only at the addresses reached by the first
accepted execution. Induction reconstructs its prefix under the new
oracle. Equality of the step digest selects the same row of sixteen
trial addresses, including every rejected candidate.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin.Calls

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open LinkDigest (place toDigest)
open LinkPath (Hash)
open LinkWire (Transcript Rounds)
open Fp128 (F readScalar?)

private theorem prefix_fold {S : Type} (f : S → ℕ → Option S) (trace : ℕ → S)
    (n : ℕ) (init : S) (zero : trace 0 = init)
    (step : ∀ i, i < n → f (trace i) i = some (trace (i+1))) :
    (List.range n).foldlM f init = some (trace n) := by
  induction n with
  | zero =>
    rw [List.range_zero,List.foldlM_nil,zero]
    rfl
  | succ n ih =>
    rw [List.range_succ,List.foldlM_append,ih (fun i hi => step i (Nat.lt_succ_of_lt hi))]
    simp only [List.foldlM_cons,List.foldlM_nil,Option.bind_eq_bind,Option.bind_some,
      step n (Nat.lt_succ_self n),Option.pure_def]

private theorem push_prefix {A : Type} {xs : Array A} {x : A} {i : ℕ}
    (read : xs[i]? = some x) : (xs.extract 0 i).push x = xs.extract 0 (i+1) := by
  obtain ⟨live,rfl⟩ := Array.getElem?_eq_some_iff.mp read
  exact (Array.extract_succ_right (Nat.zero_lt_succ _) live).symm

private def roundPrefix (H : Hash) (wire : ByteArray) (t : Transcript) (i : ℕ) : Rounds :=
  ⟨toP3Digest (state H wire (toDigest t.state0) i),t.bodies.extract 0 i,t.point.extract 0 i⟩

attribute [local irreducible] LinkDigest.read readScalar? support LinkGame.stateAt

private theorem one_round (F' : LinkDigest.Full) (wire : ByteArray) (i : ℕ)
    (prev next : Digest64) (bs : Array (Array F)) (rs : Array F) (a b x : F)
    (bound : i < 32)
    (c0 : readScalar? wire (LinkGame.start i) = some a)
    (c2 : readScalar? wire (LinkGame.start i+16) = some b)
    (step : F' (.inl (.step ⟨prev,⟨i,bound⟩,a,b⟩)) = next)
    (draw : LinkDigest.read (LinkGame.row F' next) = some x) :
    LinkGame.round? F' wire ⟨toP3Digest prev,bs,rs⟩ i =
      some ⟨toP3Digest next,bs.push #[a,b],rs.push x⟩ := by
  simp only [LinkGame.round?,c0,c2,Option.bind_eq_bind,Option.bind_some,dite_eq_left bound,
    toDigest,ofP3Digest_toP3Digest,step,draw,Option.pure_def]

variable {H H' : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
  {t : Transcript}

private theorem stable_step (h : Receipt H nv ctx root air wire t)
    (same : ∀ q ∈ support h, H' q = H q) (i : ℕ) (hi : i < nv) :
    LinkGame.round? (H' ∘ place) wire (roundPrefix H wire t i) i =
      some (roundPrefix H wire t (i+1)) := by
  obtain ⟨bound,a,b,x,body,point,c0,c2,coeff,_,after,hit⟩ := h.rounds.round i hi
  let prev := state H wire (toDigest t.state0) i
  let next := state H wire (toDigest t.state0) (i+1)
  have key : message H wire (toDigest t.state0) i = ⟨prev,⟨i,bound⟩,a,b⟩ := by
    rw [message,coeff,show Fin.ofNat 32 i = ⟨i,bound⟩ from Fin.ext (Nat.mod_eq_of_lt bound)]
  have changed := same _ ((covered h).step i hi)
  rw [key] at changed
  have step : (H' ∘ place) (.inl (.step ⟨prev,⟨i,bound⟩,a,b⟩)) = next :=
    changed.trans after.symm
  have values : LinkGame.row (H' ∘ place) next = LinkGame.row (H ∘ place) next :=
    funext fun j => same _ ((covered h).draw i hi j)
  have read : LinkDigest.read (LinkGame.row (H' ∘ place) next) = some x := by
    rw [values]
    exact hit
  have done := one_round (H' ∘ place) wire i prev next
    (t.bodies.extract 0 i) (t.point.extract 0 i) a b x bound c0 c2 step read
  rw [push_prefix body,push_prefix point] at done
  exact done

theorem rounds_stable (h : Receipt H nv ctx root air wire t)
    (same : ∀ q ∈ support h, H' q = H q) :
    (List.range nv).foldlM (LinkGame.round? (H' ∘ place) wire)
      (Rounds.mk t.state0 #[] #[]) = some ⟨t.finalState,t.bodies,t.point⟩ := by
  have initial : roundPrefix H wire t 0 = ⟨t.state0,#[],#[]⟩ := by
    have start : state H wire (toDigest t.state0) 0 = toDigest t.state0 := by
      rw [state,LinkGame.stateAt]
    rw [roundPrefix,start,toP3Digest_ofP3Digest,
      Array.extract_empty_of_stop_le_start (Nat.le_refl _),
      Array.extract_empty_of_stop_le_start (Nat.le_refl _)]
  have result := prefix_fold (LinkGame.round? (H' ∘ place) wire)
    (roundPrefix H wire t) nv _ initial (stable_step h same)
  have bodies : t.bodies.size ≤ nv := h.rounds.bodies.le
  have points : t.point.size ≤ nv := h.rounds.point.le
  rw [result,roundPrefix,(boundaries h).2.2.1,toP3Digest_ofP3Digest,
    Array.extract_eq_self_of_le bodies,Array.extract_eq_self_of_le points]

end Cryptix.CertiAkita.LinkCoin.Calls
