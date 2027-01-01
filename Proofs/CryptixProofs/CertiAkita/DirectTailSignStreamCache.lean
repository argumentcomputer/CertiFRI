import CryptixProofs.CertiAkita.DirectTailReadout
import CryptixProofs.CertiAkita.DirectPairCached

/-!
# A bounded second product using the actual child lane bank

Only live indices occur in the weighted sum. Equality of the two
challenge families at those indices suffices for the multiplier
and hence for every branch of the product program. The only source
of the cached digest values is the bank of physical oracle queries.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (E F)
open Reduction (Claims Pending)
open TraceLine (Hash Claim)
open Product (Instance Request ShellTape)
open Product.Physical (frozen reader)
open Product.Physical.Pair (replay replay_bound replay_exact childReads child_bound child_lane)
open Cryptix.CertiAkita.Direct.Sequential (Packet Evaluation secondTicket afterSecond lineTicket outside)
open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

private theorem live_shift (d e n digits startT startE : ℕ)
    (direct blocks radix : Array E) {f g : ℕ → QuadShell.Challenge}
    (live : ∀ i, i < n → f i = g i) (low high l : Array E) :
    Product.shiftedTerms d e n digits startT startE direct blocks radix f low high l =
    Product.shiftedTerms d e n digits startT startE direct blocks radix g low high l := by
  apply QuadField.model_injective
  unfold Product.shiftedTerms
  dsimp only
  rw [Product.sum_model,Product.sum_model]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [live i.val i.isLt]

private theorem child_image (h : Second.Header) (c : Claims) (s : Array F) (alpha : E)
    (xs : List E) (H : Hash) :
    @Product.imageTerms _ (ShellTape.ofHash ((childReads h).run H))
        (Product.second h c s alpha) xs =
      @Product.imageTerms _ (Product.Physical.tape H) (Product.second h c s alpha) xs := by
  unfold Product.imageTerms
  dsimp only
  exact congrArg (· - _) (live_shift _ _ _ _ _ _ _ _ _ (child_lane h H) _ _ _)

theorem child_verify (h : Second.Header) (c : Claims) (s : Array F) (H : Hash)
    (sc raw : ByteArray) :
    let p := Instance.carried h c s
    @Instance.verify _ (ShellTape.ofHash ((childReads h).run H)) p sc raw =
      @Instance.verify _ (Product.Physical.tape H) p sc raw := by
  intro p
  have weights : @Instance.publicWeight _ (ShellTape.ofHash ((childReads h).run H)) p =
      @Instance.publicWeight _ (Product.Physical.tape H) p := by
    funext a xs
    simp only [p,Instance.publicWeight,Product.evalSecond,child_image]
  have first : @Instance.initial _ (ShellTape.ofHash ((childReads h).run H)) p =
      @Instance.initial _ (Product.Physical.tape H) p := rfl
  unfold Instance.verify
  rw [weights,first]

def childRequest (b : Packet) (h : Second.Header) (c : Claims) : Program Evaluation :=
  match Product.right b h c with
  | none => .pure none
  | some r =>
    (childReads h).bind fun table =>
      andThen? (@Request.run _ (ShellTape.ofHash table) r) fun z =>
        .pure (some ⟨z.1,z.2,Second.nextSession h b.second z.1 z.2⟩)

theorem childRequest_bound (b : Packet) (h : Second.Header) (c : Claims) :
    (childRequest b h c).QueryBound 285 := by
  unfold childRequest
  split
  · trivial
  · next r _ =>
    refine (child_bound h).bind (m:=29) fun table => ?_
    exact bound_next (m:=0) (@Product.cost _ (ShellTape.ofHash table)
      r.problem r.sumProof r.productProof) (fun _ => by trivial)

private theorem child_run (b : Packet) (h : Second.Header) (c : Claims) (r : Request)
    (H : Hash) (ok : Product.right b h c = some r) :
    (@Request.run _ (ShellTape.ofHash ((childReads h).run H)) r).run H =
      (@Request.run _ (Product.Physical.tape H) r).run (outside H) := by
  obtain ⟨s,_,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  obtain rfl := Option.some.inj eq
  simp only [Request.run,child_verify,@Product.unmasked _ (Product.Physical.tape H)]

theorem childRequest_exact (b : Packet) (h : Second.Header) (c : Claims) (H : Hash) :
    (childRequest b h c).run H =
      @Product.process₂ _ (Product.Physical.tape H) (outside H) b h c := by
  unfold childRequest Product.process₂
  cases ok : Product.right b h c with
  | none => simp only [OracleComp.run_pure,Option.bind_eq_bind,Option.bind_none]
  | some r =>
    simp only [OracleComp.run_bind,run_next,OracleComp.run_pure,child_run b h c r H ok,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]

end Cryptix.CertiAkita.Direct.Tail.Sign
