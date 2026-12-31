import CryptixProofs.CertiAkita.CubeTape
import CryptixProofs.CertiAkita.CoordinatePairOutcome

/-!
# Reading the nine direct neighbors from the recursive tape

The original seed is at index zero. Follow the first subtree until
the desired axis, then take the first element of the next subtree.
The offset is exactly the length of the preceding complete subtree.
The chosen positions depend only on the schedule. There is no search
through replies and no additional verifier call.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

def offset (i : Axis) : List Axis → ℕ
  | [] => 0
  | j :: ds => if i = j then 3^ds.length else offset i ds

theorem location (ds : List Axis) (c : Seed) (u : Coins ds) (i : Axis) (mem : i ∈ ds) :
    let d := Pair.replace i c (replacement ds u i)
    (word ds c u)[offset i ds]? = some d ∧ (half ds c u)[offset i ds]? = some d := by
  induction ds generalizing c with
  | nil => contradiction
  | cons j ds ih =>
    obtain ⟨a,l,r⟩ := u
    simp only [replacement,word,half,offset,List.append_assoc]
    by_cases h : i = j
    · subst j
      have repl : Pair.replace i (replacement ds l) a i = a := Function.update_self ..
      have le := (word_length ds c l).le
      obtain ⟨⟨ys,eq⟩,⟨zs,eq'⟩⟩ := starts ds (Pair.replace i c a) r
      rw [repl,ite_eq_left rfl,List.getElem?_append_right le,List.getElem?_append_right le,
        word_length,Nat.sub_self,eq,eq']
      exact ⟨rfl,rfl⟩
    · have repl : Pair.replace j (replacement ds l) a i = replacement ds l i :=
        Function.update_of_ne h ..
      have head := (ih c l ((List.mem_cons.mp mem).resolve_left h)).1
      have lt := (List.getElem?_eq_some_iff.mp head).choose
      rw [repl,ite_eq_right h,List.getElem?_append_left lt,List.getElem?_append_left lt]
      exact ⟨head,head⟩

theorem offsets : ∀ i : Axis, offset i axes = 3^(7-i.val) ∧ offset i axes < 3281 :=
  by decide +kernel

def pick (i : Axis) : Fin (3280+1) := ⟨offset i axes,(offsets i).2⟩

def positions : Fin 9 → Fin (3280+1) := Fin.cases 0 pick

theorem schedule : (List.ofFn positions).map Fin.val = [0,2187,729,243,81,27,9,3,1] :=
  by decide +kernel

theorem unique_positions : Function.Injective positions := by
  have distinct : ∀ a b, positions a = positions b → a = b := by decide +kernel
  exact fun _ _ => distinct _ _

attribute [local irreducible] tape

variable (c : Seed) (u : Coins axes)

theorem picked (i : Axis) :
    tape c u (pick i) = Pair.replace i c (replacement axes u i) := by
  have eq := (location axes c u i (by simp [axes,Axis])).2
  rw [←tape_eq,List.getElem?_ofFn,dite_eq_left (offsets i).2] at eq
  exact Option.some.inj eq

theorem varies (fresh : Fresh axes c u) (i j : Axis) :
    (sample c).get j ≠ (sample (tape c u (pick i))).get j ↔ j = i := by
  rw [picked]
  exact Pair.apart i c _ (by rw [Pair.replace,Function.update_self];exact fresh i) j

abbrev Log := Fin (3280+1) → Reply

def project (z : Log) : Adaptive.History := z ∘ positions

theorem projected (z : Log) :
    project z 0 = z 0 ∧ ∀ i : Axis, project z i.succ = z (pick i) :=
  ⟨rfl,fun _ => rfl⟩

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
