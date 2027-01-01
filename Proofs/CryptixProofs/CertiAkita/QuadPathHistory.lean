import CryptixProofs.CertiAkita.QuadPathWalk

/-!
# Charging an incorrect initial claim to the actual round history

In the absence of a marked row an incorrect claim stays incorrect
on every accepted prefix. The final round has no variables left, so
the direct evaluation of the public comparison would have to fail.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiFRI.P3 (Digest64)
open LinkDigest (toDigest)
open LinkPath (Hash)
open QuadHeader (Receipt)
open QuadWire (Header Progress offset round? start)
open QuadRound (Target Cursor Wrong beginAt step)
open QuadField (E model)

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : Digest64}
    {h : Header} (ok : Receipt H nv ctx root air wire h) {L : Policy} {t : Target}

structure Live (L : Policy) (p : Input) (G : Full) (t : Target) (j : ℕ) (u : Progress) : Prop where
  digest : state p G j = toDigest u.state
  seen : Before L p G j t (cursor u)
  length : (cursor u).point.length = j
  wrong : Wrong t (cursor u) (t.n - j)

theorem live (selected : L ok.startKey ok.bindKey (toDigest h.state) = some t)
    (initial : t.initial = QuadWire.initial h) (dim : t.n = nv)
    (wrong : Wrong t (beginAt t) t.n) (low : QuadCube.LowDegree t.n t.table)
    (clean : ¬Marked L (chosen ok) (H ∘ place))
    {j : ℕ} {u : Progress} (lt : j ≤ nv) (run : prefix? H wire h j = some u) :
    Live L (chosen ok) (H ∘ place) t j u := by
  induction j generalizing u with
  | zero =>
    have base : u = start h := (Option.some.inj run).symm
    subst u
    have e : cursor (start h) = beginAt t := by rw [beginAt,initial]; rfl
    exact ⟨chosen_state ok,e.symm ▸ starting ok selected,rfl,by rw [e,Nat.sub_zero]; exact wrong⟩
  | succ j ih =>
    obtain ⟨v,a,b,r,hv,ha,hb,hr,rfl⟩ := prefix_succ u run
    have prev := ih (Nat.le_of_succ_le lt) hv
    have read := parse_body ok j lt (state (chosen ok) (H ∘ place) j) ha hb
    have digest := state_step ok lt v.state prev.digest
    have draw : QuadDraw.draw? (rows (H ∘ place) (state (chosen ok) (H ∘ place) (j+1)) 0) =
        some r := by
      rw [digest]
      exact hr
    let nextState : Progress :=
      ⟨next H wire j v.state,v.point.push r,QuadWire.update v.claim a b r⟩
    have e : cursor nextState = step (cursor v) a b r := by
      simp only [cursor,nextState,Array.toList_push,List.map_append,List.map_cons,
        List.map_nil,step]
    refine ⟨digest,?_,?_,?_⟩
    · rw [e]
      exact prev.seen.advance read draw
    · rw [e]
      simp only [step,List.length_append,prev.length,List.length_singleton]
    · rw [e]
      intro miss
      have cap : j < 32 := by rcases ok.selected with rfl | rfl <;> omega
      apply clean
      refine ⟨j,cap,(event_iff ..).mpr ⟨t,cursor v,prev.seen,a,b,r,read,draw,
        low,t.n-(j+1),?_,?_,not_ne_iff.mpr miss⟩⟩
      · rw [prev.length]; omega
      · rw [show t.n-(j+1)+1 = t.n-j by omega]
        exact prev.wrong

theorem found (selected : L ok.startKey ok.bindKey (toDigest h.state) = some t)
    (initial : t.initial = QuadWire.initial h) (dim : t.n = nv)
    (wrong : Wrong t (beginAt t) t.n) (low : QuadCube.LowDegree t.n t.table)
    {u : Progress} (run : QuadWire.rounds? (channel H) h wire = some u)
    (final : model u.claim = t.table (u.point.toList.map model)) :
    Marked L (chosen ok) (H ∘ place) := by
  by_contra clean
  change prefix? H wire h h.nv = some u at run
  rw [ok.nv_eq] at run
  have bad := (live ok selected initial dim wrong low clean le_rfl run).wrong
  rw [dim,Nat.sub_self] at bad
  exact bad final

end Cryptix.CertiAkita.QuadPath
