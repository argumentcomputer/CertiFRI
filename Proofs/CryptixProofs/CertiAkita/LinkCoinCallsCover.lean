import CryptixProofs.CertiAkita.LinkCoinCallsList

/-!
# Address coverage on the accepted path

The round key is formed from the actual canonical coefficients,
and its answer selects the state used by all sixteen index-three
trials. The post-header trials and sign blocks use the seed and
initial state recorded in the same receipt.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin.Calls

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open LinkDigest (Space place toDigest)
open LinkPath (Hash)
open LinkWire (Transcript)

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
  {t : Transcript} (h : Receipt H nv ctx root air wire t)

structure Covers (h : Receipt H nv ctx root air wire t) (xs : Finset Space) : Prop where
  seed : parent (.start (startKey h)) ∈ xs
  bind : parent (.bind (bindKey h)) ∈ xs
  gold : ∀ j : Fin 5, ∀ i : Fin 16, goldPlace (toDigest t.seed) (goldIndex j i) ∈ xs
  sign : ∀ side : Bool, ∀ i : Fin 65536, i.val < 2^(nv/2) → ∀ b : Fin 2,
    signPlace (toDigest t.seed) (signIndex side i b) ∈ xs
  post : ∀ j : Fin 3, ∀ i : Fin 16, postPlace (toDigest t.state0) (postIndex j i) ∈ xs
  step : ∀ i, i < nv → parent (.step (message H wire (toDigest t.state0) i)) ∈ xs
  draw : ∀ i, i < nv → ∀ j : Fin 16, drawPlace (state H wire (toDigest t.state0) (i+1)) j ∈ xs
  session : sessionPlace root t.finalState ∈ xs

private theorem included {a : Space}
    (mem : a ∈ short H wire nv (toDigest t.seed) (toDigest t.state0)) : a ∈ support h :=
  List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ mem)))

private theorem sign_pair (d : Digest64) (side : Bool) (i : Fin 65536) (b : Fin 2) :
    signPlace d (signIndex side i b) ∈ signPair d i.val := by
  have eq : Fin.ofNat 65536 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [signPair,eq,List.mem_append]
  cases side with
  | false => exact .inl (List.mem_ofFn.mpr ⟨b,rfl⟩)
  | true => exact .inr (List.mem_ofFn.mpr ⟨b,rfl⟩)

private theorem round_mem (i : ℕ) (hi : i < nv) {a : Space}
    (mem : a ∈ round H wire (toDigest t.state0) i) : a ∈ support h :=
  included h (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
    (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,mem⟩)))))))

theorem covered (h : Receipt H nv ctx root air wire t) : Covers h (support h) := by
  constructor
  · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
  · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · intro j i
    exact included h (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨goldIndex j i,rfl⟩)))
  · intro side i hi b
    refine included h (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
      (List.mem_append.mpr (.inl ?_))))))
    exact List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr hi,sign_pair _ side i b⟩
  · intro j i
    exact included h (List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inl (List.mem_ofFn.mpr ⟨postIndex j i,rfl⟩)))))
  · intro i hi
    exact round_mem h i hi (List.mem_cons_self ..)
  · intro i hi j
    exact round_mem h i hi (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))

theorem boundaries (h : Receipt H nv ctx root air wire t) :
    H (parent (.start (startKey h))) = toDigest t.seed ∧
    H (parent (.bind (bindKey h))) = toDigest t.state0 ∧
    state H wire (toDigest t.state0) nv = toDigest t.finalState ∧
    toP3Digest (H (sessionPlace root t.finalState)) = t.session :=
  ⟨h.seed.symm,h.initial.symm,h.rounds.last.symm,h.session.symm⟩

attribute [local irreducible] LinkDigest.read

theorem round_exact (h : Receipt H nv ctx root air wire t) (i : ℕ) (hi : i < nv) :
    let m := message H wire (toDigest t.state0) i
    let next := state H wire (toDigest t.state0) (i+1)
    m.index.val = i ∧ t.bodies[i]? = some #[m.c0,m.c2] ∧
    LinkWire.body wire i = LinkDigest.body m ∧
    H (parent (.step m)) = next ∧
    LinkDigest.read (fun j => H (drawPlace next j)) = t.point[i]? := by
  obtain ⟨bound,a,b,x,body,point,_,_,coeff,raw,after,hit⟩ := h.rounds.round i hi
  have key : message H wire (toDigest t.state0) i =
      ⟨state H wire (toDigest t.state0) i,⟨i,bound⟩,a,b⟩ := by
    rw [message,coeff,show Fin.ofNat 32 i = ⟨i,bound⟩ from Fin.ext (Nat.mod_eq_of_lt bound)]
  dsimp only
  rw [key]
  exact ⟨rfl,body,raw,after.symm,hit.trans point.symm⟩

end Cryptix.CertiAkita.LinkCoin.Calls
