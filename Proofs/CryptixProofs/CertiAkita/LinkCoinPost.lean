import CryptixProofs.CertiAkita.LinkCoinPostFault

/-!
# A single rejection-aware post-report error event

All three challenge streams are part of a uniform 48-digest row.
The signs, public factors, matrix and moment array are fixed here.
Once sign-test failure is excluded, an accepted false link either
hides a wrong moment evaluation or a wrong batched probe.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open Cryptix.CertiFRI.Oracle
open Fp128 (F le)
open Fp128.Ext (scalar)
open LinkDigest (Row toDigest)
open LinkSign (K Signs Wrong)
open LinkCombined (Claims Test Invalid SignMiss MomentMiss)


variable {I J : Type} [Fintype I] [Fintype J]

def PostError (X : I → J → K) (c : Claims I J K) (signs : Signs I J) (v : PostRow) : Prop :=
  ∃ r s w : F, post v 0 = some r ∧ post v 1 = some s ∧ post v 2 = some w ∧
    Test X c ((signs,scalar r,scalar s),scalar w) ∧
    Invalid X c (signs,scalar r,scalar s)

theorem post_split (X : I → J → K) (c : Claims I J K) (signs : Signs I J)
    (clean : ¬ SignMiss X signs) (v : PostRow) (h : PostError X c signs v) :
    SeenTwo (MomentFault X c signs) (splitPost v).1 ∨
    SeenThree (BatchFault X c signs) (splitPost v) := by
  obtain ⟨r,s,w,hr,hs,hw,pass,invalid⟩ := h
  have accepted := (LinkCombined.test_iff X c ((signs,scalar r,scalar s),scalar w)).mp pass
  by_cases moment : MomentFault X c signs (scalar r) (scalar s)
  · exact .inl ⟨r,s,hr,hs,moment⟩
  · right
    refine ⟨r,s,w,hr,hs,hw,?_,accepted.2.2⟩
    by_contra accurate
    exact (LinkCombined.invalid_iff ..).mp invalid
      (LinkCombined.correct_of_checks accepted clean moment accurate)

theorem post_rate (X : I → J → K) (c : Claims I J K) (signs : Signs I J)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32) (clean : ¬ SignMiss X signs) :
    FractionLE (PostError X c signs) (16*834/2^128) := by
  have moments : FractionLE (fun x : (Row × Row) × Row =>
      SeenTwo (MomentFault X c signs) x.1) (16*130/2^128) :=
    (moment_stream_rate X c signs cells).comap Balanced.fst
  have combined := (moments.or (batch_stream_rate X c signs)).comap
    (Balanced.of_equiv splitEquiv)
  have sum : (16*130/2^128 : ℝ) + 16*704/2^128 = 16*834/2^128 := by norm_num
  exact (combined.mono_right sum.le).mono_left (post_split X c signs clean)

theorem post_error_concrete {X : I → J → K} {c : Claims I J K} {signs : Signs I J}
    (v : PostRow) (d : P3.Digest64) (r s w : F)
    (agree : ∀ j i, v (postIndex j i) = toDigest (WideAir.hashParts "IX.Akita.LDraw01"
      [d.toBytes,le 4 j.val,le 4 i.val]))
    (hr : LinkWire.draw? d 0 = some r) (hs : LinkWire.draw? d 1 = some s)
    (hw : LinkWire.draw? d 2 = some w)
    (pass : Test X c ((signs,scalar r,scalar s),scalar w))
    (invalid : Invalid X c (signs,scalar r,scalar s)) : PostError X c signs v :=
  ⟨r,s,w,(post_concrete v d 0 (agree 0)).trans hr,
    (post_concrete v d 1 (agree 1)).trans hs,(post_concrete v d 2 (agree 2)).trans hw,
    pass,invalid⟩

end Cryptix.CertiAkita.LinkCoin
