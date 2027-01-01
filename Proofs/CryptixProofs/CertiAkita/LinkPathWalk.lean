import CryptixProofs.CertiAkita.LinkPathPrice
import CryptixProofs.CertiAkita.LinkKernel

/-!
# Locate a false-to-true round in an accepted history

The recorded prefix determines the omitted coefficients through
the honest verifier updates. The induction consumes the exact
transmitted bodies and the actual accepted challenge at each index.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open LinkDigest (Full)
open LinkRound (Target Cursor Hit Wrong beginAt step)
open Fp128 (F)
open Fp128.Ext (scalar)

def Aligned (p : Input) (H : Full) (i : ℕ) (bs : List (Array F)) (rs : List F) :=
  ∀ k b r, bs[k]? = some b → rs[k]? = some r →
    b = #[(p.coeffs (i+k)).1,(p.coeffs (i+k)).2] ∧
    LinkDigest.read (rows H (state p H (i+k+1))) = some r

variable {L : Policy} {p : Input} {H : Full} {t : Target}
    {s : Cursor} {i n : ℕ} {bs : List (Array F)} {rs : List F}
    {b : Array F} {r last : F}

theorem Aligned.tail (a : Aligned p H i (b::bs) (r::rs)) :
    Aligned p H (i+1) bs rs := by
  intro k u y hb hy
  simpa only [Nat.add_assoc,Nat.add_comm 1 k] using a (k+1) u y hb hy

def Before (L : Policy) (p : Input) (H : Full) (i : ℕ) (t : Target) (s : Cursor) :=
  recover L (rows H) (keys p H i) (state p H i) = some (t,s)

theorem Before.advance (here : Before L p H i t s)
    (read : LinkDigest.read (rows H (state p H (i+1))) = some r) :
    Before L p H (i+1) t (step s (p.coeffs i).1 (p.coeffs i).2 r) := by
  unfold Before at *
  rw [recover_step,here]
  simp only [Option.bind_some,Option.bind_eq_bind,read,Option.pure_def]

theorem found (low : LinkCube.LowDegree t.n t.table) (capacity : t.n ≤ 32)
    (history : BookSum.History 2 s.value (List.replicate n none) bs rs last)
    (actual : Aligned p H i bs rs) (before : Before L p H i t s)
    (depth : s.point.length = i) (count : i+n = t.n)
    (wrong : Wrong t s n)
    (final : scalar last = t.table (s.point ++ rs.map scalar)) :
    Marked L p H := by
  induction n generalizing i s bs rs with
  | zero =>
    cases history
    exact False.elim (wrong (by simpa only [List.map_nil,List.append_nil,LinkCube.cube] using final))
  | succ n ih =>
    rw [List.replicate_succ] at history
    cases history with
    | @cons _ next _ x _ a _ us xs round tail =>
      obtain ⟨ha,hx⟩ := actual 0 a x rfl rfl
      rw [Nat.add_zero] at ha hx
      subst a
      let s' := step s (p.coeffs i).1 (p.coeffs i).2 x
      have update : s'.value = next := Option.some.inj (BookSum.round_iff.mpr round)
      by_cases miss : Wrong t s' n
      · refine ih (s := s') (i := i+1) (bs := us) (rs := xs) ?_ actual.tail
          (before.advance hx) ?_ (by omega) miss ?_
        · rw [update]; exact tail
        · simp [s',step,depth]
        · simpa only [s',step,List.map_cons,List.append_assoc,List.singleton_append] using final
      · refine ⟨i,by omega,(event_iff ..).mpr ⟨t,s,before,x,hx,low,n,?_,wrong,?_⟩⟩
        · omega
        · exact miss

theorem starting (selected :
    L p.seed ⟨seedHash p H,p.reports,p.size⟩ (state p H 0) = some t) :
    Before L p H 0 t (beginAt t) := by
  unfold Before
  rw [keys,binding,recover,selected]
  rfl

end Cryptix.CertiAkita.LinkPath
