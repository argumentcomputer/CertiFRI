import CryptixProofs.CertiAkita.InteractiveBytes
import CryptixProofs.CertiAkita.HonestTranscript

/-!
# An honest byte-level witness for the extraction game

The responder encodes the existing prover's proof on the given tape.
It has no access to a challenge index. The extractor only sees the
measured bytes and uses the same decoder as on arbitrary provers.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Transcript

open FoldExtract

variable {q : ℕ} [NeZero q] (p : Params q)

private def toPacket (bs : ByteArray) (h : bs.size = Wire.byteSize p) : Packet p :=
  fun j => (bs[j.val]'(h.symm ▸ j.isLt)).toFin

omit [NeZero q] in
private theorem bytes_packet (bs : ByteArray) (h : bs.size = Wire.byteSize p) :
    bytes p (toPacket p bs h) = bs := by
  apply ByteArray.ext
  simp only [bytes, toPacket, UInt8.ofFin_toFin, ByteArray.getElem_eq_getElem_data]
  apply Array.ext
  · rw [Array.size_ofFn]
    exact h.symm
  · intro i hi hj
    rw [Array.getElem_ofFn]

variable (f : ℕ → Fin q) (r : Point q) (cap : ℕ) (seed : Challenge p)

/-- Use zero only on tapes of the wrong shape. On scheduled tapes
the proof below establishes successful serialization. -/
def send (d : Coins q) : Packet p :=
  match h : Wire.encode p (p.prove f r d) with
  | some bs => toPacket p bs (Wire.encode_size p _ _ h)
  | none => fun _ => 0

theorem parse_send (s : Slot p) (hc : p.Covers) (hr : r.blocks.length = p.vars)
    (hterminal : q / 2 ≤ p.cap) :
    parse p (send p f r (tape p seed s)) = submitted p f r seed s := by
  have h := (submitted_accepts p f r 0 seed s hc hr hterminal).2
  obtain ⟨bs, hb⟩ := Wire.encode_of_verify p _ _ _ _ _ h
  unfold submitted at hb ⊢
  unfold send
  split
  · next b he =>
    rw [parse, bytes_packet, Wire.decode_encode p _ _ he]
    rfl
  · next he => rw [hb] at he; contradiction

theorem sent_histories (hc : p.Covers) (hr : r.blocks.length = p.vars)
    (hterminal : q / 2 ≤ p.cap) :
    histories p (schedule p) (parse p) (send p f r ∘ probes p seed) =
      submitted p f r seed := by
  funext s
  simp only [histories, Function.comp_apply, probes, queries, Equiv.apply_symm_apply]
  exact parse_send p f r seed s hc hr hterminal

/-- The output is computed from the measured proofs alone. It recovers
the original ordered source digits on honest histories. -/
theorem exact_digits (half : Fin q) (hhalf : half + half = 1)
    (hc : p.Covers) (hr : r.blocks.length = p.vars) (hterminal : q / 2 ≤ p.cap)
    (i : Fin p.count) (j : Fin p.width) :
    (result p seed (histories p (schedule p) (parse p) (send p f r ∘ probes p seed)) half).source
      i j = Source.block p.n f i.val j.val := by
  rw [sent_histories p f r seed hc hr hterminal]
  exact submitted_source p f r seed half hhalf hc i j

theorem opens_one (half third : Fin q) (hhalf : half + half = 1)
    (hthird : third + third + third = 1) (hq : 2 < q)
    (hc : p.Covers) (hr : r.blocks.length = p.vars)
    (hcap : 2*p.count ≤ cap) (hterminal : q / 2 ≤ p.cap) :
    opens p seed (statement p f r cap) (Strategy.deterministic (send p f r)) initial half = 1 := by
  let st := statement p f r cap
  have valid := fun s => submitted_accepts p f r cap seed s hc hr hterminal
  have hv (i : Fin (N p+1)) :
      wireTest p st (probes p seed i) (send p f r (probes p seed i)) := by
    rw [← check_eq_wire, check, probes, queries, parse_send p f r seed _ hc hr hterminal]
    exact valid (schedule p i)
  apply Strategy.honest_event _ _ _ hv _ initial_norm
  rw [recovered, sent_histories p f r seed hc hr hterminal]
  have align := fun k => submitted_aligned p f r cap seed k half hhalf hq hc hr hcap
  have same := submitted_samePaths p f r seed half hhalf hc
  refine (assemble p seed st _ half third hq hhalf hthird valid).resolve_right ?_
  exact fun h => h.elim (fun ha => ha align) (fun hd => hd.1 same)

namespace Reference

def params : Params 13 := ⟨fun i => Fin.ofNat 13 (i*i+2*i+3), 1, 2, 4, 6⟩
def source (i : ℕ) := Fin.ofNat 13 (i+1)
def point : Point 13 := ⟨2,3,[4]⟩

theorem probe_count : N params + 1 = 456192 := by
  rw [count_eq, slot_count_exact]
  decide +kernel

theorem nonvacuous (c : Challenge params) :
    opens params c (statement params source point 4)
      (Strategy.deterministic (send params source point)) initial 7 = 1 :=
  opens_one params source point 4 c 7 9 (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide)

end Reference
end Cryptix.CertiAkita.Quantum.Transcript
