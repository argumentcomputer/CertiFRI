import CryptixProofs.CertiAkita.PairedFamilyKey
import CryptixProofs.CertiAkita.PairedFamilyBound

/-!
# The APQ2 extraction script consumes the measured frame

The table resolver is selected before the oracle. On a parse failure or
a commitment mismatch the script returns none. Its only oracle access
is the 100-query paired execution for the exact parsed statement.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public

open Fp128
open Cryptix.CertiBlake2b (Digest64)
open FirstFold (Setup)
open Pinned.MatrixWitness (Witness Success)

abbrev Resolver := Statement → Grid

def fallback : Statement := ⟨.zero,Vector.replicate 16 0⟩

def label (bs : ByteArray) : Statement := ((parse? bs).map Prod.fst).getD fallback

def matchesTable (s : Setup) (table : Resolver) (st : Statement) :=
  st.cm = commit s (table st)

instance (s : Setup) (table : Resolver) (st : Statement) :
    Decidable (matchesTable s table st) := by
  unfold matchesTable
  infer_instance

variable (s : Setup) (context : Digest64 → OuterGkr.Context) (table : Resolver)

def contextOf (st : Statement) := context st.claim

def packet (bs : ByteArray) :=
  match parse? bs with
  | none => ByteArray.empty
  | some (st,b) => if matchesTable s table st then b else ByteArray.empty

def extract (bs : ByteArray) : Sequence.Comp (Family.Domain Statement) (Option Witness) :=
  match parse? bs with
  | none => .pure none
  | some (st,b) =>
    if matchesTable s table st then Family.extract s (contextOf context) table st b
    else .pure none

theorem extract_cost (bs : ByteArray) : (extract s context table bs).QueryBound 100 := by
  rw [extract]
  split
  · exact Cryptix.CertiFRI.Oracle.OracleComp.queryBound_pure ..
  · split
    · exact Family.cost ..
    · exact Cryptix.CertiFRI.Oracle.OracleComp.queryBound_pure ..

theorem extract_eq (bs : ByteArray) :
    extract s context table bs =
      Family.extract s (contextOf context) table (label bs) (packet s table bs) := by
  unfold extract label packet
  cases read : parse? bs with
  | none => rfl
  | some p =>
    obtain ⟨st,b⟩ := p
    dsimp only [Option.map_some,Option.getD_some]
    split <;> rfl

theorem extraction_iff (bs : ByteArray) (H : Family.Hash Statement) :
    Success s ((extract s context table bs).run H) ↔
      ∃ st b, parse? bs = some (st,b) ∧ matchesTable s table st ∧
        Paired.verifyWith (Family.airCoins (H ∘ Sum.inl) st) (Family.last (H ∘ Sum.inr) st)
          s (context st.claim) st.cm b = true ∧
        Matrix s (context st.claim) (table st) b
          (Family.airCoins (H ∘ Sum.inl) st) (Family.last (H ∘ Sum.inr) st) := by
  unfold extract
  cases parse? bs with
  | none => simp [Success,Cryptix.CertiFRI.Oracle.OracleComp.run_pure]
  | some p =>
    obtain ⟨st,b⟩ := p
    simp only [Option.some.injEq,Prod.mk.injEq]
    split
    · next valid =>
      rw [Family.witness_iff]
      constructor
      · rintro ⟨verified,proof⟩
        exact ⟨st,b,⟨rfl,rfl⟩,valid,by rw [show st.cm = _ from valid]; exact verified,proof⟩
      · rintro ⟨_,_,⟨rfl,rfl⟩,_,verified,proof⟩
        rw [show st.cm = _ from valid] at verified
        exact ⟨verified,proof⟩
    · next invalid =>
      constructor
      · rintro ⟨_,impossible,_⟩; cases impossible
      · rintro ⟨_,_,⟨rfl,rfl⟩,valid,_⟩; contradiction

end Cryptix.CertiAkita.OuterAir.Paired.Public
