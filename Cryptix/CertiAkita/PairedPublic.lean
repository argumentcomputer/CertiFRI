import Cryptix.CertiAkita.PairedPublicWire

/-!
# Statement-scoped public verifier for an experimental AFQ2 packet

Only the header and scope are new. The inner decoder, extra work on
selected AIR draws, shared setup and both response checks are the
existing ones. The application supplies a deterministic context map
for the public claim. This module allocates no Ix wire tag.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Public

open Cryptix.CertiBlake2b

def verifyWith (air : Statement → OuterAir.Oracle 9) (folds : Statement → Paired.Coins)
    (s : FirstFold.Setup) (context : Digest64 → OuterGkr.Context) (bs : ByteArray) : Bool :=
  match parse? bs with
  | none => false
  | some (st,b) =>
    Paired.verifyWith (fun k => Work.filter k (air st k)) (folds st) s (context st.claim) st.cm b

def verify := verifyWith raw fold

variable (air : Statement → OuterAir.Oracle 9) (folds : Statement → Paired.Coins)
    (s : FirstFold.Setup) (context : Digest64 → OuterGkr.Context) (bs : ByteArray)

theorem verify_iff :
    verifyWith air folds s context bs = true ↔
      ∃ st b, parse? bs = some (st,b) ∧
        Paired.verifyWith (fun k => Work.filter k (air st k)) (folds st) s
          (context st.claim) st.cm b = true := by
  cases h : parse? bs with
  | none => simp [verifyWith,h]
  | some p =>
    obtain ⟨st,b⟩ := p
    rw [verifyWith,h]
    constructor
    · exact fun yes => ⟨st,b,rfl,yes⟩
    · rintro ⟨st',b',eq,yes⟩
      cases Option.some.inj eq
      exact yes

theorem canonical (ok : verifyWith air folds s context bs = true) :
    bs.size < 100000 ∧ ∃ st o, bs = encode st (Paired.encode o) ∧
      Paired.Fits o ∧ (Paired.encode o).size < 99676 := by
  obtain ⟨st,b,parse,ok⟩ := (verify_iff ..).mp ok
  obtain ⟨size,bytes⟩ := (parse_iff ..).mp parse
  unfold Paired.verifyWith at ok
  obtain ⟨o,read,_⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨fits,rfl⟩ := (Paired.decode_iff ..).mp read
  refine ⟨size,st,o,bytes.symm,fits,?_⟩
  rw [←bytes,encoded_size] at size
  omega

theorem oversize (large : 100000 ≤ bs.size) :
    verifyWith air folds s context bs = false := by
  rw [verifyWith,parse?,ite_eq_left large]

theorem verify_encoded (st : Statement) (b : ByteArray) :
    verifyWith air folds s context (encode st b) = true ↔
      b.size < 99676 ∧ Paired.verifyWith (fun k => Work.filter k (air st k)) (folds st)
        s (context st.claim) st.cm b = true := by
  by_cases h : b.size < 99676
  · have read := (parse_iff (encode st b) st b).mpr
      ⟨by rw [encoded_size];omega,rfl⟩
    rw [verifyWith,read,and_iff_right h]
  · rw [oversize _ _ _ _ _ (by rw [encoded_size];omega)]
    simp [h]

end Cryptix.CertiAkita.OuterAir.Paired.Public
