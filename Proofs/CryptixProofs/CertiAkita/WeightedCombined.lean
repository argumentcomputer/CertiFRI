import CryptixProofs.CertiAkita.WeightedQueryClassify
import CryptixProofs.CertiAkita.WeightedScope
import CryptixProofs.CertiAkita.WeightedLaterStable
import CryptixProofs.CertiAkita.WeightedTerminalStable

/-!
# One database predicate for the entire weighted M22 verifier

Absorb numbers and the work key's predecessor select a stage before
looking at the current answer. The sets of keys supporting the three
tests are pairwise disjoint, even for two distinct candidate answers.
Consequently a single per-key rate covers all the rounds.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Complete

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle Cryptix.CertiWHIR.Qrom
open scoped Classical

private theorem tags {k : WhirQromX} {r n : UInt64} {s t : Digest64} {b : ByteArray}
    (a : absorbKeyInfoOfOpt (some k) = some (r,s,b))
    (p : powKeyInfoOfOpt (some k) = some (n,t)) : False := by
  cases k with
  | compress => cases a
  | hash d bb =>
    unfold absorbKeyInfoOfOpt at a
    dsimp only at a
    split at a
    · next eq =>
      have same := beq_iff_eq.mp eq
      subst d
      cases p
    · cases a

attribute [local irreducible] dbAbsorbInfo absorbKeyInfoOfOpt powKeyInfoOfOpt

variable {scope : Scope} {D : Table} {k : WhirQromX} {y z : WhirQromY}
  {seed : Entry.Seed} {start : Terminal.Seed}

theorem early_later (a : Query.joint scope D k y) (b : Later.mark seed D k z) : False := by
  rcases Query.classified a with ⟨r,s,c,key,le⟩ | ⟨n,s,_,_,_,key,pre⟩ <;>
    rcases Later.classified b with ⟨r',s',c',other,ge,_⟩ | ⟨n',s',r',_,_,_,other,post,ge⟩
  · cases key.symm.trans other
    omega
  · exact tags key other
  · exact tags other key
  · cases key.symm.trans other
    cases pre.symm.trans post
    exact absurd ge (by decide)

theorem before_terminal
    (a : Query.joint scope D k y ∨ Later.mark seed D k y) (b : Terminal.mark start D k z) :
    False := by
  obtain ⟨r,s,c,key,ge,_⟩ := Terminal.classify b
  rcases a with early | later
  · rcases Query.classified early with ⟨_,_,_,other,le⟩ | ⟨_,_,_,_,_,other,_⟩
    · cases key.symm.trans other
      omega
    · exact tags key other
  · rcases Later.classified later with ⟨_,_,_,other,_,le⟩ | ⟨_,_,_,_,_,_,other,_,_⟩
    · cases key.symm.trans other
      omega
    · exact tags key other

def sourceMark (f : Source.Reader) : Test := fun D k y =>
  (Query.joint (f D) D k y ∨ Later.mark (Source.seed f) D k y) ∨
    Terminal.mark (Entry.terminal (Source.seed f)) D k y

def mark (scope : Scope) := sourceMark (fun _ => scope)

theorem stable {f : Source.Reader} (steady : Source.Steady f) : Stable (sourceMark f) := by
  intro D x u nc free fresh k y safe
  have law := Source.lawful steady
  exact or_congr (or_congr (Source.stable steady D x u nc free fresh k y safe)
    (Later.stable law D x u nc free fresh k y safe))
    (Terminal.stable_terminal _ law D x u nc free fresh k y safe)

private theorem exclusive {A B : WhirQromY → Prop} {p : ℝ}
    (a : FractionLE A p) (b : FractionLE B p) (apart : ∀ {y z}, A y → B z → False) :
    FractionLE (fun y => A y ∨ B y) p := by
  by_cases h : ∃ y, A y
  · obtain ⟨y,hit⟩ := h
    exact a.mono_left fun _ e => e.resolve_right (apart hit)
  · exact b.mono_left fun y e => e.resolve_left (fun hy => h ⟨y,hy⟩)

theorem rate (f : Source.Reader) (D : Table) (k : WhirQromX) :
    FractionLE (sourceMark f D k) ((3/4:ℝ)/2^259) :=
  exclusive
    (exclusive (Query.joint_rate (f D) D k) (Later.rate (Source.seed f) D k) early_later)
    (Terminal.rate259 (Entry.terminal (Source.seed f)) D k) before_terminal

theorem clean_parts {f : Source.Reader} (clean : ¬Trouble (sourceMark f) D) :
    ¬Trouble (Query.joint (f D)) D ∧ ¬Later.Hit (Source.seed f) D ∧
    ¬∃ k y, D k = some y ∧ Terminal.mark (Entry.terminal (Source.seed f)) D k y := by
  refine ⟨?_,?_,?_⟩
  · rintro (col|⟨k,y,key,hit⟩)
    · exact clean (.inl col)
    · exact clean (.inr ⟨k,y,key,.inl (.inl hit)⟩)
  · rintro ⟨k,y,key,hit⟩
    exact clean (.inr ⟨k,y,key,.inl (.inr hit)⟩)
  · rintro ⟨k,y,key,hit⟩
    exact clean (.inr ⟨k,y,key,.inr hit⟩)

end Cryptix.CertiAkita.BlindedHop.Weighted.Complete
