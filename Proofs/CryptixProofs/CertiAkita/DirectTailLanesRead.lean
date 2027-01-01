import CryptixProofs.CertiAkita.DirectTailLanesCache

/-!
# Tail evaluation from a finite signed tape

The public coefficient computation only inspects block indices
strictly below the profile count. All calls at those indices are
present in the finite oracle trace. The executable evaluation and
the cached evaluation therefore agree at BLAKE2b-512.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open TraceLine (Hash)
open QuadProduct (encodeRow encodeRow_size)
open Fp128 (le le_size)
open DigitCheck (frame_size frame_nil frame_inj limit)
open OracleSplit (hide join)

open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace trace_bind)
open QuadShell (Challenge)
open QuadField (E F)

theorem imageTerms_congr (h : Header) (setup : Array F) (ch ch' : ℕ → Challenge)
    (l : Array E) (g : Reduction.Projection.Grid)
    (same : ∀ i, i < blocks h.a → ch i = ch' i) :
    imageTerms h setup ch l g = imageTerms h setup ch' l g := by
  unfold imageTerms
  dsimp only
  apply congrArg (fun z => z - _)
  apply QuadField.model_injective
  rw [Product.sum_model,Product.sum_model]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [same b.val b.isLt]

theorem evaluateWith_congr (h : Header) (setup : Array F) (ch ch' : ℕ → Challenge)
    (alpha : E) (xs : List E) (same : ∀ i, i < blocks h.a → ch i = ch' i) :
    evaluateWith h setup ch alpha xs = evaluateWith h setup ch' alpha xs := by
  dsimp only [evaluateWith]
  rw [imageTerms_congr h setup ch ch' _ _ same]

theorem evaluate_cached (G : Hash) (h : Header) (setup : Array F) (alpha : E) (xs : List E) :
    evaluateWith h setup (cachedTape G h) alpha xs =
      evaluateWith h setup (tape G h) alpha xs :=
  evaluateWith_congr h setup _ _ alpha xs (cachedTape_live G h)

theorem evaluate_cached_blake (h : Header) (setup : Array F) (alpha : E) (xs : List E) :
    evaluateWith h setup (cachedTape blake h) alpha xs = evaluate h setup alpha xs := by
  rw [evaluate_cached,tape_blake,evaluate]

theorem readTape_mem (G : Hash) (h : Header) (room : (seedMessage h).size ≤ limit)
    (z : Space) (y : Digest64) :
    (z,y) ∈ trace G (readTape h) ↔ (∃ i, tapeAddress G h room i = z) ∧ G z = y := by
  rw [readTape_trace G h room,List.mem_cons,seedFrom_live G h room]
  constructor
  · rintro (eq|mem)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨none,rfl⟩,rfl⟩
    · obtain ⟨i,live,eq⟩ := List.mem_map.mp mem
      rw [List.mem_reverse,List.mem_range] at live
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨some ⟨i,live⟩,rfl⟩,rfl⟩
  · rintro ⟨⟨(_|i),rfl⟩,rfl⟩
    · exact .inl rfl
    · exact .inr (List.mem_map.mpr ⟨i.val,by rw [List.mem_reverse,List.mem_range];exact i.isLt,rfl⟩)

theorem parsed_tape_counts (G : Hash) {a : Profile} {prev : TraceLine.Claim}
    {raw : ByteArray} {h : Header} (ok : header? a prev raw = some h) :
    ((trace G (readTape h)).length = 46 ∧ (seedMessage h).size = 1404) ∨
    ((trace G (readTape h)).length = 70 ∧ (seedMessage h).size = 1436) := by
  obtain ⟨input,profile,_,_,valid⟩ := header_fields ok
  rw [readTape_exact G ok,seedMessage_size,input,profile,valid.1]
  cases a <;> decide +kernel

end Cryptix.CertiAkita.Direct.Tail
