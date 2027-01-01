import Cryptix.CertiAkita.BookTerminal

/-!
# Exact slices of the four recovered terminal rows

The verifier appends the recovered rows one at a time. The loop invariant
records that extracting each completed ring gives precisely the result of
the corresponding call to the checked recovery function.
-/

namespace Cryptix.CertiAkita.BookTerminal

open BookSparse (Challenge)
open BookRing (recover? recover_spec)
open Fp128 (F)

theorem ring_left (a b : Array F) (i : Nat) (bound : i*64+64 ≤ a.size) :
    ring (a ++ b) i = ring a i := by
  rw [ring,ring,Array.extract_append,Nat.sub_eq_zero_of_le bound,
    Array.extract_empty_of_stop_le_start (Nat.zero_le _),Array.append_empty]

theorem ring_right (a b : Array F) (n i : Nat) (len : a.size = n*64) :
    ring (a ++ b) (n+i) = ring b i := by
  rw [ring,ring,Array.extract_append,Array.extract_empty_of_size_le_start (by omega),
    Array.empty_append,len]
  congr 1 <;> omega

theorem ring_size (a : Array F) (i : Nat) (bound : i*64+64 ≤ a.size) :
    (ring a i).size = 64 := by
  rw [ring,Array.size_extract]
  omega

private theorem assembled (f : Nat → Option (Array F))
    (width : ∀ i r, f i = some r → r.size = 64)
    (n : Nat) (out : Array F)
    (h : (List.range n).foldlM (fun acc i => (fun x => acc ++ x) <$> f i) #[] = some out) :
    out.size = n*64 ∧ ∀ i, i < n → f i = some (ring out i) := by
  induction n generalizing out with
  | zero =>
    rw [List.range_zero,List.foldlM_nil] at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl,fun i lt => False.elim (Nat.not_lt_zero i lt)⟩
  | succ n ih =>
    rw [List.range_succ,List.foldlM_append] at h
    obtain ⟨a,run,last⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨len,rows⟩ := ih a run
    rw [List.foldlM_cons] at last
    obtain ⟨_,read,done⟩ := Option.bind_eq_some_iff.mp last
    obtain rfl := Option.some.inj done
    obtain ⟨r,get,rfl⟩ := Option.map_eq_some_iff.mp read
    have size := width _ _ get
    refine ⟨by rw [Array.size_append,len,size,Nat.succ_mul],?_⟩
    intro i hi
    by_cases prev : i < n
    · rw [ring_left _ _ _ (by omega)]
      exact rows i prev
    · obtain rfl : i = n := by omega
      rw [ring,← len,Array.extract_append_right,Array.extract_eq_self_of_le (Nat.le_of_eq size)]
      exact get

private def collect (f : Nat → Option (Array F)) (n : Nat) : Option (Array F) := do
  let mut out := #[]
  for i in [:n] do
    let row ← f i
    out := out ++ row
  return out

private theorem collect_eq (f : Nat → Option (Array F)) (n : Nat) :
    collect f n = (List.range n).foldlM (fun acc i => (fun x => acc ++ x) <$> f i) #[] := by
  have len : ([:n] : Std.Legacy.Range).size = n := by
    change (n - 0 + 1 - 1) / 1 = n
    omega
  simp only [collect,Std.Legacy.Range.forIn_eq_forIn_range',bind_pure_comp]
  rw [List.forIn_yield_eq_foldlM (fun i (_ : Array F) => f i) (fun _ a x => a ++ x) #[],
    List.range_eq_range',len,bind_pure]

attribute [local irreducible] BookRing.recover? partialSum

theorem solveRows_spec {cs : Array Challenge} {t c inv az out : Array F}
    (h : solveRows? cs t c inv az = some out) :
    out.size = 256 ∧ ∀ i : Fin 4,
      recover? c inv (partialSum cs t 4 i.val) (ring az i.val) = some (ring out i.val) := by
  let f := fun i => recover? c inv (partialSum cs t 4 i) (ring az i)
  change collect f 4 = some out at h
  rw [collect_eq] at h
  have width (i : Nat) (r : Array F) (ok : f i = some r) : r.size = 64 :=
    (recover_spec (c := c) (v := inv) (before := partialSum cs t 4 i)
      (target := ring az i) ok).1
  obtain ⟨len,rows⟩ := assembled f width 4 out h
  exact ⟨len,fun i => rows i.val i.isLt⟩

end Cryptix.CertiAkita.BookTerminal
