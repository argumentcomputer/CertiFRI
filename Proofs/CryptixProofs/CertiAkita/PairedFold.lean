import Cryptix.CertiAkita.PairedWire
import CryptixProofs.CertiAkita.FirstFold
import CryptixProofs.CertiAkita.FirstFoldBinding

/-!
# Paired verification on the same statement

The executable checks the commitment, scalar and opening images once.
Every accepted packet entails both full root relations. A successful
honest generation gives these same two verifications at its actual work
nonce. The size gate is explicit.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128 OuterGkr
open Fp128.QuadraticRoot (Point)
open Fp128.QuadraticResponse (Challenges Response Bounded response_bound)
open FirstFold (Setup checkRows Equations rows_iff)

variable {s : Setup} {t : Grid} {ctx : Context} {r : Request} {b pre : ByteArray}

theorem both (s : Setup) (cm : Commitment) (r : Request) (p : Point)
    (o : FirstFold.Opening) (z : Response) (a c : Challenges) :
    checkRows s cm r p o a = true ∧ secondRows s p o z c = true ↔
    checkRows s cm r p o a = true ∧ checkRows s cm r p (again o z) c = true := by
  simp only [FirstFold.checkRows,secondRows,again,Bool.and_eq_true]
  apply and_congr_right
  rintro ⟨⟨⟨⟨⟨⟨⟨_,pt⟩,v⟩,_⟩,_⟩,_⟩,d⟩,b⟩
  constructor
  · rintro ⟨⟨⟨bound,re⟩,im⟩,eq⟩
    exact ⟨⟨⟨⟨⟨⟨⟨bound,pt⟩,v⟩,re⟩,im⟩,eq⟩,d⟩,b⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨bound,_⟩,_⟩,re⟩,im⟩,eq⟩,_⟩,_⟩
    exact ⟨⟨⟨bound,re⟩,im⟩,eq⟩

theorem at_iff (G : Coins) (s : Setup) (cm : Commitment) (r : Request)
    (p : Point) (o : Proof) :
    checkAt G s cm r p o = true ↔
      let h := answers G (ticket cm r p o)
      work (h 16) = true ∧ checkRows s cm r p o.first (left h) = true ∧
        checkRows s cm r p (again o.first o.second) (right h) = true := by
  simp only [checkAt,Bool.and_eq_true,and_assoc,both]

def Accepted (H : Oracle 9) (G : Coins) (s : Setup) (ctx : Context)
    (cm : Commitment) (b : ByteArray) :=
  ∃ (o : Proof) (r : Request) (p : Point),
    decode? b = some o ∧ requestWith H ctx cm o.pre = some r ∧ r.point = p.coords ∧
    let h := answers G (ticket cm r p o)
    work (h 16) = true ∧ checkRows s cm r p o.first (left h) = true ∧
      checkRows s cm r p (again o.first o.second) (right h) = true

theorem accepted_iff (H : Oracle 9) (G : Coins) (s : Setup) (ctx : Context)
    (cm : Commitment) (b : ByteArray) :
    verifyWith H G s ctx cm b = true ↔ Accepted H G s ctx cm b := by
  simp only [verifyWith,Option.any_eq_true,Point.ofCoords_iff,at_iff,Accepted]
  constructor
  · rintro ⟨o,read,r,run,p,pt,ok⟩
    exact ⟨o,r,p,read,run,pt,ok⟩
  · rintro ⟨o,r,p,read,run,pt,ok⟩
    exact ⟨o,read,r,run,p,pt,ok⟩

/-- No commitment-binding premise. Every row here concerns the submitted
B inputs and D partials, including when the proof is adversarial. -/
theorem accepts (b : ByteArray) (ok : verify b = true) :
    b.size < 100000 ∧ ∃ (s : Setup) (o : Proof) (r : Request) (p : Point),
      setup? seed = some s ∧ Fits o ∧ encode o = b ∧
      Work.request? 9 Example.context Example.commitment o.pre = some r ∧ r.point = p.coords ∧
      let h := answers blake (ticket Example.commitment r p o)
      work (h 16) = true ∧
      Equations s Example.commitment r p o.first (left h) ∧
      Equations s Example.commitment r p (again o.first o.second) (right h) := by
  unfold verify at ok
  split at ok
  · contradiction
  next lim =>
    obtain ⟨s,setup,h⟩ := Option.any_eq_true _ _ |>.mp ok
    obtain ⟨o,r,p,read,run,pt,passed,a,b'⟩ := (accepted_iff ..).mp h
    obtain ⟨fits,eq⟩ := (decode_iff ..).mp read
    exact ⟨Nat.lt_of_not_ge lim,s,o,r,p,setup,fits,eq,run,pt,passed,
      (rows_iff ..).mp a,(rows_iff ..).mp b'⟩

theorem found {x : Statement} {limit : ℕ} {n : V2.Nonce} (h : find? x limit = some n) :
    work (answers blake (x,n) 16) = true := by
  unfold find? at h
  split at h
  · cases h
  dsimp only at h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  generalize List.range' _ _ _ = ns at h
  induction ns with
  | nil => simp at h
  | cons i is ih =>
    rw [List.forIn_cons] at h
    dsimp only [bind, pure, Id.run] at h
    by_cases good : work (HashPrefix.resume (HashPrefix.prepare personal (lane x 16)) (le 4 i)) = true
    · rw [ite_eq_left good] at h
      cases h
      rw [HashPrefix.resume_eq _ _ _ (by rw [le_size];decide)] at good
      exact good
    · rw [ite_eq_right good] at h
      exact ih h

theorem size (o : Proof) (width : o.pre.size = byteSize 9) :
    (encode o).size = 77503 + FirstFold.partialSize (FirstFold.compact o.first.partials) +
      (QuadraticResponse.active o.first.z + QuadraticResponse.active o.second) * 1216 := by
  simp only [encode,tail,FirstFold.encode,FirstFold.coefficients,ByteArray.size_append,width,
    show header.size = 4 by decide +kernel,o.nonce.property,FirstFold.tag_size,FirstFold.images,
    FirstFold.words_size,QuadraticRoot.encode_size,FirstFold.partial_size,
    QuadraticResponse.sparse_size,QuadraticResponse.columnSize,show byteSize 9 = 11340 by decide +kernel,
    show ∀ i, (lengthCode i).size = 2 from fun _ => rfl]
  omega

end Cryptix.CertiAkita.OuterAir.Paired
