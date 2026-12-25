import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFixDeep
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamRoundsLe
import Cryptix.CertiFRI.P3.ZkFixedLevels

/-!
# No opening group past the last layer, and every fixed weight in the record

The levels `cumLogArity sched j`, `j ≤ |sched|`, of a schedule of positive arities strictly
increase (`cumLogArity_lt`). An opening group of round `j` of the reference shape sits at the
log height `d + b` of a log degree `d` of its batch (`mem_refOps`). When `d` is a layer height
plus one, the layers at rounds (`layersAtRoundsB`) put that log height on level
`cumLogArity sched h` of its layer `h`, so `j = h ≤ R` (`le_rOf_of_layer`).

* `fixWithin_of`: **`FixWithin`** at `R = rOf pk`, from the layers at rounds and
  `fixAtLayersB`: every fixed matrix has the log degree of a layer plus one;
* `fixCover_of`: **`FixCover`** from `fixCoverB` on the reference shape.

The fixed matrix of an inactive circuit has the log degree of its fixed height plus one, which
need not be a layer height plus one; `fixAtLayersB` is what rules a fixed matrix past round `R`
out. A key with such a matrix on a level past the last layer is outside the model, which rolls
nothing in past round `R`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights

/-! ## The levels of the schedule strictly increase -/

theorem cumLogArity_succ {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    cumLogArity l (i + 1) = cumLogArity l i + l[i] := by
  unfold cumLogArity
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hi]
  simp

theorem cumLogArity_lt {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a) {i : ℕ} :
    ∀ {j : ℕ}, i < j → j ≤ l.length → cumLogArity l i < cumLogArity l j
  | 0, hij, _ => absurd hij (Nat.not_lt_zero _)
  | j + 1, hij, hj => by
    have hjl : j < l.length := by omega
    rw [cumLogArity_succ hjl]
    have ha := hpos _ (List.getElem_mem hjl)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · have := cumLogArity_lt hpos h hjl.le
      omega
    · subst h
      omega

/-- **A level of the schedule is reached after one number of rounds only.** -/
theorem eq_of_cumLogArity_eq {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a) {i j : ℕ} (hi : i ≤ l.length)
    (hj : j ≤ l.length) (h : cumLogArity l i = cumLogArity l j) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (cumLogArity_lt hpos hij hj).ne
  · rfl
  · exact absurd h (cumLogArity_lt hpos hij hi).ne'

/-! ## The opening groups of a round of the reference shape -/

theorem claimLogDegrees_eq_shape {EF D : Type} (claims : Array (CommitmentOpening EF D)) :
    claimLogDegrees claims = (claimShape claims).map (·.map (·.logDegree)) := by
  simp [claimLogDegrees, claimShape, Function.comp_def]

/-- **An opening group of round `j` sits at a log degree of its batch**, on level
`cumLogArity sched j`, the log height plus the level being the first domain. -/
theorem mem_ops_of_claims (pub : SinglePublic) (sr : StarkRun) (op : Opened) {j : ℕ}
    {o : OpeningRef}
    (ho : o ∈ levelOpenings pub.sys.fri.logBlowup (claimShape (claimsOfRun pub sr op))
      (pubLogMaxHeight pub) (cumLogArity (pubSchedule pub) j)) :
    (∃ d ∈ (pubLogDegrees pub).getD o.batch [], o.logHeight = d + pub.sys.fri.logBlowup) ∧
      o.logHeight + cumLogArity (pubSchedule pub) j = pubLogMaxHeight pub := by
  obtain ⟨hmem, hlev⟩ := Exec.HonestTensor.mem_levelOpenings ho
  refine ⟨?_, hlev⟩
  obtain ⟨mats, ms, hmats, hms, hh, -⟩ := Exec.HonestTensor.exists_of_mem_openingRefs hmem
  refine ⟨ms.logDegree, ?_, hh⟩
  rw [← claimLogDegrees_claimsOfRun pub sr op, claimLogDegrees_eq_shape,
    List.getD_eq_getElem?_getD, List.getElem?_map, hmats]
  exact List.mem_map_of_mem (List.mem_of_getElem? hms)

variable {n w S P WR : ℕ} (pk : ProvingKey) (cl : Fin n → ColLayout w)
  (pre : StarkChal → Array (Array (Array Ext)))

theorem mem_refOps {j : ℕ} {o : OpeningRef}
    (ho : o ∈ refOps (S := S) (P := P) (WR := WR) pk cl pre j) :
    (∃ d ∈ (pubLogDegrees pk.pub).getD o.batch [], o.logHeight = d + pk.pub.sys.fri.logBlowup) ∧
      o.logHeight + cumLogArity (pubSchedule pk.pub) j = pubLogMaxHeight pk.pub :=
  mem_ops_of_claims pk.pub _ _ ho

/-! ## Rounds of the layers -/

/-- **An opening group at a layer height is opened at the round of its layer**, so at a round
`≤ R`: from the layers at rounds and a nonempty schedule of positive arities. -/
theorem le_rOf_of_layer (hB : layersAtRoundsB pk.pub = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) {j x : ℕ}
    (hj : j ≤ (pubSchedule pk.pub).length)
    (hx : x + cumLogArity (pubSchedule pk.pub) j = pubLogMaxHeight pk.pub) {l : ℕ}
    (hl : l ∈ pubLayers pk.pub) (hxl : x = l + 1 + pk.pub.sys.fri.logBlowup) :
    j ≤ rOf pk := by
  obtain ⟨h, hh, rfl⟩ := List.getElem_of_mem hl
  have e := List.all_eq_true.mp hB h (List.mem_range.mpr hh)
  simp only [beq_iff_eq] at e
  unfold lvlOfLayer at e
  rw [List.getD_eq_getElem _ _ hh] at e
  have hR := rOf_le_of_layersAtRounds pk hB hr hpos
  have hhR : h ≤ rOf pk := by unfold rOf; omega
  have hcum : cumLogArity (pubSchedule pk.pub) h = cumLogArity (pubSchedule pk.pub) j := by
    omega
  have := eq_of_cumLogArity_eq hpos (hhR.trans hR) hj hcum
  omega

/-- **No fixed opening group past round `R`**, from the layers at rounds and `fixAtLayersB`. -/
theorem fixWithin_of (hB : layersAtRoundsB pk.pub = true)
    (hfl : ZkFixedLevels.fixAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) :
    FixWithin (S := S) (P := P) (WR := WR) pk cl pre (rOf pk) := by
  intro j hj hRj o ho hb
  obtain ⟨⟨d, hd, hod⟩, hlev⟩ := mem_refOps pk cl pre ho
  rw [hb] at hd
  have hfl' : ((pubLogDegrees pk.pub).getD 3 []).all
      (fun d => (pubLayers pk.pub).any fun l => l + 1 == d) = true := hfl
  obtain ⟨l, hl, hld⟩ := List.any_eq_true.mp (List.all_eq_true.mp hfl' d hd)
  rw [beq_iff_eq] at hld
  have := le_rOf_of_layer pk hB hr hpos hj hlev hl (by omega)
  omega

/-! ## The weights of the record -/

/-- **Every opening group of a selected batch, on a level of the schedule, has a weight in the
record**, from `coverB`. -/
theorem cover_of_coverB {sel : ℕ → Bool} {lb lg : ℕ} {sch : List ℕ} {sh : ClaimShape}
    {mw mo : ℕ} (h : ZkFixedLevels.coverB sel lb lg sch sh mw mo = true) {j : ℕ}
    (hj : j ≤ sch.length) {oo : OpeningRef × ℕ}
    (hoo : oo ∈ (levelOpenings lb sh lg (cumLogArity sch j)).zipIdx) (hs : sel oo.1.batch = true) :
    oo.2 < mo ∧ oo.1.width ≤ mw := by
  simp only [ZkFixedLevels.coverB, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h j (by omega) oo hoo with h | h
  · rw [hs] at h
    exact absurd h (by decide)
  · exact h

/-- **`FixCover` from `fixCoverB`** on the reference shape. -/
theorem fixCover_of {mw mo : ℕ}
    (h : ZkFixedLevels.fixCoverB pk.pub.sys.fri.logBlowup (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub) (refShape (S := S) (P := P) (WR := WR) pk cl pre) mw mo = true) :
    FixCover (S := S) (P := P) (WR := WR) pk cl pre mw mo :=
  fun j hj oo hoo hb => cover_of_coverB h hj hoo (by rw [hb]; rfl)

end Cryptix.CertiFRI.Zk.WholeProof
