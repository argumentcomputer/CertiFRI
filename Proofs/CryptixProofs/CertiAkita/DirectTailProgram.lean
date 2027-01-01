import CryptixProofs.CertiAkita.DirectTailProgramRun
import CryptixProofs.CertiAkita.DirectTailWire

/-!
# Physical BLAKE2b replay of the packed-tail reader

Each live query uses the exact product tag and length framing. The
incoming claim bounds the prior length, and the walk keeps the cursor
within 22 coordinates. Short work nonces reject on both sides. No
successful parsing, work or terminal equality is assumed.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F)
open Reduction (Cursor Pending)
open Product (Query)
open DigitCheck (Program)
open LinkDigest (blake)
open TraceLine (Claim)
open Cryptix.CertiFRI.Oracle (OracleComp)
open scoped Classical

theorem sample_blake (q : Query) (size : q.pre.size ≤ 32768)
    (pt : q.cursor.point.length ≤ 22) :
    sample blake q = Reduction.draw? productTag
      (parts q.pre q.alpha q.cursor q.low q.high q.start) q.nonce := by
  by_cases len : q.nonce.size = 4
  · have yes : live q := ⟨size,pt,len⟩
    rw [sample,dite_eq_left yes]
    simp only [Reduction.draw?,guard,len,ite_true,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,blake,addr,tag,Query.parts,Tail.parts,List.cons_append,List.nil_append]
  · have no : ¬live q := fun h => len h.2.2
    rw [sample,dite_eq_right no,Reduction.draw?,guard,ite_eq_right len]
    rfl

theorem ask_blake {α : Type} (q : Query) (k : E → Program α)
    (size : q.pre.size ≤ 32768) (pt : q.cursor.point.length ≤ 22) :
    (ask q k).run blake = (Reduction.draw? productTag
      (parts q.pre q.alpha q.cursor q.low q.high q.start) q.nonce).bind fun x =>
        (k x).run blake := by
  rw [ask_run,sample_blake q size pt]

theorem walk_blake {pre : ByteArray} (raw : ByteArray) (a : E)
    (n off : ℕ) (c : Cursor) (size : pre.size ≤ 32768) (len : c.point.length+n ≤ 22) :
    (walk pre raw a n off c).run blake = rounds pre raw a n off c := by
  induction n generalizing off c with
  | zero => rfl
  | succ n ih =>
    rw [walk,rounds]
    cases QuadField.read? raw off with
    | none => rfl
    | some x =>
      cases QuadField.read? raw (off+32) with
      | none => rfl
      | some y =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        rw [ask_blake ⟨pre,a,c,x,y,false,_⟩ _ size (show c.point.length ≤ 22 by omega)]
        dsimp only
        congr 1
        funext r
        exact ih _ _ (by simp only [Tail.advance,List.length_append,List.length_cons,
          List.length_nil];omega)

theorem run_blake_of_size (h : Header) (setup : Array F) (proof : ByteArray)
    (size : h.prior.size ≤ 32768) :
    (program h setup (lane (seed h)) proof).run blake = Tail.run? h setup proof := by
  have len : Tail.variables h.a ≤ 22 := by cases h.a <;> decide
  rw [program,Tail.run?,guard]
  by_cases ok : setup.size = h.a.capacity ∧ proof.size = proofBytes h.a
  · rw [ite_eq_left ok,ite_eq_left ok,ask_blake (initial h proof) _ size
      (show 0 ≤ 22 by decide)]
    simp only [initial,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      DigitCheck.run_next,OracleComp.run_pure]
    congr 1
    funext a
    rw [walk_blake proof a (Tail.variables h.a) (headerBytes+4) _ size (by
      simpa only [List.length_nil,Nat.zero_add] using len)]
    rfl
  · rw [ite_eq_right ok,ite_eq_right ok]
    rfl

theorem run_blake (h : Header) (setup : Array F) (proof : ByteArray)
    (valid : Valid h.a h.prev) :
    (program h setup (lane (seed h)) proof).run blake = Tail.run? h setup proof := by
  apply run_blake_of_size
  rw [prior_size_exact,valid.1]
  cases h.a <;> decide +kernel

theorem parsed_blake {h : Header} {a : Profile} {prev : Claim} {raw : ByteArray}
    (ok : header? a prev raw = some h) (setup : Array F) (proof : ByteArray) :
    (program h setup (lane (seed h)) proof).run blake = Tail.run? h setup proof := by
  obtain ⟨input,profile,_,_,valid⟩ := header_fields ok
  apply run_blake
  rwa [input,profile]

theorem replay_blake (a : Profile) (prev : Claim) (proof : ByteArray) :
    replay? a prev proof = (do
      guard (proof.size = proofBytes a)
      let h ← header? a prev (proof.extract 0 headerBytes)
      let setup ← QuadSetup.derive? a.capacity
      (program h setup (lane (seed h)) proof).run blake) := by
  unfold replay?
  cases read : header? a prev (proof.extract 0 headerBytes) with
  | none => rfl
  | some h =>
    simp only [Option.bind_eq_bind,Option.bind_some,parsed_blake read]

end Cryptix.CertiAkita.Direct.Tail.Replay
