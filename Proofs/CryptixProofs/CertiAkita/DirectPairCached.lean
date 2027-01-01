import CryptixProofs.CertiAkita.DirectPairReplay

/-!
# Reusing the signed tape in a single observed outcome

The first product takes its lane table as input. Replaying the range
and product checks therefore requires at most 80 and 29 further queries,
respectively, including on rejected packets. Reusing the table leaves
both the carried header and the honest source response unchanged.
The child's table needs at most 256 additional lane queries.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (F)
open Reduction (Header Claims)
open Cryptix.CertiAkita.Direct.Sequential (Packet firstTicket Evaluation nextHeader afterFirst outside)
open TraceLine (Hash)
open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

def cachedRequest (b : Packet) (h : Header) (table : Hash) (c : Claims) : Program Evaluation :=
  match left b h c with
  | none => .pure none
  | some r =>
    andThen? (@Request.run _ (ShellTape.ofHash table) r) fun z =>
      .pure (some ⟨z.1,z.2,Reduction.nextSession h b.first z.1 z.2⟩)

theorem cached_request_bound (b : Packet) (h : Header) (table : Hash) (c : Claims) :
    (cachedRequest b h table c).QueryBound 29 := by
  unfold cachedRequest
  split
  · trivial
  · next r _ =>
    exact bound_next (m:=0) (@Product.cost _ (ShellTape.ofHash table)
      r.problem r.sumProof r.productProof) (fun _ => by trivial)

theorem cached_request_exact (b : Packet) (h : Header) (c : Claims) (H : Hash) :
    (cachedRequest b h (sourceTape h H) c).run H = @process₁ _ (tape H) (outside H) b h c := by
  rw [← request_exact]
  unfold cachedRequest firstRequest sourceTape
  cases left b h c with
  | none => rfl
  | some r => rw [OracleComp.run_bind]

def cachedCarry (b : Packet) (h : Header) (table : Hash) : Program Second.Header :=
  andThen? (firstTicket b h).verify fun c =>
    andThen? (cachedRequest b h table c) fun z => .pure (nextHeader b (z.pending h.next))

theorem cached_bound (b : Packet) (h : Header) (table : Hash) :
    (cachedCarry b h table).QueryBound 109 :=
  bound_next (DigitCheck.upper ..) fun c =>
    bound_next (m:=0) (cached_request_bound b h table c) fun _ => by trivial

theorem cached_exact (f : Front) (b : Packet) (h : Header) (H : Hash) :
    (cachedCarry b h (sourceTape h H)).run H = (carry b h).run H := by
  rw [carry_exact f]
  simp only [cachedCarry,run_next,OracleComp.run_pure,cached_request_exact,afterFirst,
    frozen,pipeline,Option.bind_eq_bind,Option.pure_def,Option.bind_assoc,Option.bind_some]

theorem honest_cache₁ (h : Header) (cells : Array F) (H : Hash) :
    @Fold.honest₁ _ (ShellTape.ofHash (sourceTape h H)) h cells =
      @Fold.honest₁ _ (tape H) h cells := by
  have same (b : Fin h.x.profile.width) :
      @Fold.challenges₁ _ (ShellTape.ofHash (sourceTape h H)) h b =
        @Fold.challenges₁ _ (tape H) h b := by
    have eq := lane_read h H b.val b.isLt
    unfold parentSeed at eq
    unfold Fold.challenges₁
    rw [eq]
  funext i k
  simp only [Fold.honest₁,same]

open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

def childBank (d : Digest64) : ℕ → Calls Hash
  | 0 => .pure (fun _ => Digest64.zero)
  | n+1 => .queryBind (laneAddress .second d n) fun y =>
      (childBank d n).bind fun table => .pure (Function.update table (laneAddress .second d n) y)

theorem child_bank_bound (d : Digest64) (n : ℕ) : (childBank d n).QueryBound n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [childBank,OracleComp.queryBound_queryBind_succ]
    exact fun _ => ih.bind (m:=0) (fun _ => trivial)

theorem child_bank_hit (H : Hash) (d : Digest64) (n : ℕ) {i : ℕ} (hi : i < n) :
    (childBank d n).run H (laneAddress .second d i) = H (laneAddress .second d i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [childBank,OracleComp.run_queryBind,OracleComp.run_bind,OracleComp.run_pure]
    by_cases same : laneAddress .second d i = laneAddress .second d n
    · rw [same,Function.update_self]
    · rw [Function.update_of_ne same]
      exact ih (by have : i ≠ n := fun eq => same (eq ▸ rfl);omega)

def childReads (h : Second.Header) : Calls Hash :=
  childBank (Second.seed h) (Second.blocks h.a)

theorem child_bound (h : Second.Header) : (childReads h).QueryBound 256 :=
  (child_bank_bound (Second.seed h) (Second.blocks h.a)).mono (by cases h.a <;> decide +kernel)

theorem child_lane (h : Second.Header) (H : Hash) (i : ℕ) (hi : i < Second.blocks h.a) :
    @readLane _ (ShellTape.ofHash ((childReads h).run H)) .second (Second.seed h) i =
      @readLane _ (tape H) .second (Second.seed h) i := by
  rw [actual_lane,childReads,child_bank_hit _ _ _ hi,draw]

theorem honest_cache₂ (h : Second.Header) (u : Array F) (H : Hash) :
    @Fold.honest₂ _ (ShellTape.ofHash ((childReads h).run H)) h u =
      @Fold.honest₂ _ (tape H) h u := by
  have same (b : Fin (Second.blocks h.a)) :
      @Fold.challenges₂ _ (ShellTape.ofHash ((childReads h).run H)) h b =
        @Fold.challenges₂ _ (tape H) h b := by
    unfold Fold.challenges₂
    rw [child_lane h H b.val b.isLt]
  funext i k
  simp only [Fold.honest₂,same]

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
