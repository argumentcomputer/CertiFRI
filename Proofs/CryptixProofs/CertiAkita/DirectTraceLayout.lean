import CryptixProofs.CertiAkita.DirectTraceSlots

/-!
# The two endpoints sum to the original flat opening

The low eight bits select a coefficient inside a quarter. The next
two select the quarter, and all remaining bits stay in place. Every
zero-padded coefficient appears exactly once.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.TraceLine

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F half embed u)
open Reduction (Pending)

open QuadField (K L model)
open QuadCube (basis basis_append)
open Polynomial (C X)

theorem split_exact {a : Profile} {prev : Pending} {r : Split}
    (ok : split? a prev = some r) :
    r.lo.length = 8 ∧ r.whole = prev.point ∧ r.rest.length = Second.variables a := by
  unfold split? at ok
  obtain ⟨_,fit,read⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at fit
  split at fit
  · next len =>
    have enough : 8 ≤ prev.point.length := by
      rw [len]
      cases a <;> decide +kernel
    split at read
    · next x y hi same =>
      cases read
      simp only [Split.whole,Split.rest,List.length_append,List.length_take,Nat.min_eq_left enough]
      have h := congrArg List.length same
      simp only [List.length_drop,List.length_cons] at h
      rw [← same,List.take_append_drop]
      exact ⟨trivial,rfl,by omega⟩
    · cases read
  · cases fit

theorem volume (r : Split) (h : r.lo.length = 8) :
    2^r.rest.length = 256*2^r.hi.length ∧ 2^r.whole.length = 1024*2^r.hi.length := by
  simp only [Split.whole,Split.rest,List.length_append,List.length_cons,h]
  rw [pow_add,show 8+(r.hi.length+1+1)=10+r.hi.length by omega,pow_add]
  exact ⟨rfl,rfl⟩

def layout (r : Split) (h : r.lo.length = 8) :
    Fin (2^r.rest.length) × Fin 4 ≃ Fin (2^r.whole.length) :=
  have sz := volume r h
  { toFun := fun ⟨i,j⟩ => ⟨address i.val j.val, by unfold address;omega⟩
    invFun := fun k =>
      (⟨256*(k.val/1024)+k.val%256,by omega⟩, ⟨k.val/256%4,by omega⟩)
    left_inv := by
      rintro ⟨i,j⟩
      apply Prod.ext <;> apply Fin.ext <;> simp only [address] <;> omega
    right_inv := by
      intro k
      apply Fin.ext
      simp only [address]
      omega }

theorem basis_address (r : Split) (h : r.lo.length = 8) (i : Nat) (j : Fin 4) :
    basis (r.whole.map model) (address i j.val) =
      basis (r.rest.map model) i * quarterWeight r.x r.y j := by
  have cut : r.whole.map model =
      r.lo.map model ++ ([model r.x,model r.y] ++ r.hi.map model) := by
    simp only [Split.whole,List.map_append,List.map_cons,List.cons_append,List.nil_append]
  rw [cut,Split.rest,List.map_append,basis_append,basis_append [_,_],basis_append,
    List.length_map,h,show 2^8=256 by rfl,show [model r.x,model r.y].length=2 by rfl]
  have low (v : ℕ) : basis (r.lo.map model) v = basis (r.lo.map model) (v%256) := by
    have eq := QuadCube.basis_mod (r.lo.map model) v
    rw [List.length_map,h] at eq
    exact eq.symm
  have mid (v : ℕ) : basis [model r.x,model r.y] v =
      basis [model r.x,model r.y] (v%4) := (QuadCube.basis_mod ..).symm
  rw [low (address ..),low i,mid,show address i j.val%256 = i%256 by unfold address;omega,
    show address i j.val/256%4 = j.val by unfold address;omega,
    show address i j.val/256/2^2 = i/256 by unfold address;omega,quarterWeight]
  ring

def flat (v : Array F) (pt : List E) : L :=
  ∑ i : Fin (2^pt.length), basis (pt.map model) i.val * model (embed (v.getD i.val 0))

def packed (v : Array F) (pt : List E) (s : Selector) : L :=
  ∑ i : Fin (2^pt.length), basis (pt.map model) i.val * pair s (slots v i.val)

theorem star_basis (pt : List E) (i : ℕ) :
    star (basis ((pt.map E.conj).map model) i) = basis (pt.map model) i := by
  induction pt generalizing i with
  | nil => simp [basis]
  | cons a xs ih =>
    simp only [List.map_cons,QuadCube.basis_cons,QuadField.model_conj,star_mul,ih]
    split <;> simp [mul_comm]

theorem two_endpoints (r : Split) (h : r.lo.length = 8) (v : Array F) :
    flat v r.whole =
      packed v r.rest (weights r.x r.y).1 +
      star (packed v (r.rest.map E.conj) (weights r.x r.y).2) := by
  unfold flat packed
  rw [← Equiv.sum_comp (layout r h) (fun i => basis (r.whole.map model) i.val *
    model (embed (v.getD i.val 0))),Fintype.sum_prod_type]
  have e : 2^r.rest.length = 2^(r.rest.map E.conj).length := by rw [List.length_map]
  rw [← Equiv.sum_comp (finCongr e) (fun i => basis ((r.rest.map E.conj).map model) i.val *
    pair (weights r.x r.y).2 (slots v i.val)),star_sum,← Finset.sum_add_distrib]
  simp only [finCongr_apply,Fin.val_cast]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul,star_basis,mul_comm (star (pair ..)),← mul_add,selector_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change basis (r.whole.map model) (address i.val j.val) * model (embed (raw v i.val j)) = _
  rw [basis_address r h,mul_assoc]

end Cryptix.CertiAkita.Direct.TraceLine
