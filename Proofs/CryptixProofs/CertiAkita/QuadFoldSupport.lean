import CryptixProofs.CertiAkita.QuadFoldRun
import CryptixProofs.CertiAkita.QuadRootSupport

/-!
# Digest support of an issued p275 first-fold challenge

A seed request costs twelve compression blocks. Each active lane
requires one more address with one compression block. The support
includes every active lane, even if the caller evaluates it later.
The fixed AIR oracle and any subsequent response or opening check
are outside this count.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadFold

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open LinkDigest (Space)
open LinkPath (Hash)
open LinkCoin.Calls (blocks)
open QuadRoot (Packet)
open WideAir (Public)

private def lanes (seed : Digest64) (n : ℕ) : Finset Space :=
  (Finset.range n).image fun i => QuadLane.addr seed (Fin.ofNat 2048 i)

private theorem lanes_count (seed : Digest64) (n : ℕ) : (lanes seed n).card ≤ n :=
  Finset.card_image_le.trans_eq (Finset.card_range n)

private theorem lanes_mem (seed : Digest64) {n : ℕ} (i : Fin 2048) (hi : i.val < n) :
    QuadLane.addr seed i ∈ lanes seed n := by
  have eq : Fin.ofNat 2048 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr hi,congrArg (QuadLane.addr seed) eq⟩

private theorem lane_blocks (seed : Digest64) (n : ℕ) :
    (∑ z ∈ lanes seed n, blocks z) ≤ n := by
  have one : (∑ z ∈ lanes seed n, blocks z) = ∑ _ ∈ lanes seed n, (1 : ℕ) := by
    refine Finset.sum_congr rfl fun z mem => ?_
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact QuadLane.addr_blocks seed _
  rw [one]
  simpa using lanes_count seed n

private theorem costs (s : Finset Space) (d : Digest64) (n : ℕ)
    (q : Space) (count : blocks q = 12) :
    (insert q (s ∪ lanes d n)).card ≤ s.card + n + 1 ∧
    (∑ z ∈ insert q (s ∪ lanes d n), blocks z) ≤ 12 + ((∑ z ∈ s, blocks z) + n) := by
  have length := (Finset.card_union_le s (lanes d n)).trans
    (Nat.add_le_add_left (lanes_count d n) s.card)
  have union : (∑ z ∈ s ∪ lanes d n, blocks z) ≤
      (∑ z ∈ s, blocks z) + ∑ z ∈ lanes d n, blocks z := by
    rw [← Finset.sum_union_inter]
    exact Nat.le_add_right _ _
  have work := union.trans (Nat.add_le_add_left (lane_blocks d n) _)
  refine ⟨(Finset.card_insert_le q _).trans (Nat.add_le_add_right length 1),?_⟩
  by_cases old : q ∈ s ∪ lanes d n
  · rw [Finset.insert_eq_of_mem old]
    exact work.trans (Nat.le_add_left _ _)
  · rw [Finset.sum_insert old,count]
    exact Nat.add_le_add_left work 12

def Supported (H : Hash) (A : WhirHashOracle) (x : Public) (b : Packet) (out : Issue) : Prop :=
  ∃ s : Finset Space, s.card ≤ 264344 ∧ (∑ z ∈ s, blocks z) ≤ 272728 ∧
    (out.checked.header.nv = 30 → s.card ≤ 132244 ∧ (∑ z ∈ s, blocks z) ≤ 140626) ∧
    ∀ G : Hash, (∀ q ∈ s, G q = H q) →
      issue A G x b = some out ∧
      ∀ i : Fin 2048, i.val < (if out.checked.header.nv = 30 then 1024 else 2048) →
        QuadLane.draw G out.challenge i = QuadLane.draw H out.challenge i

variable {H : Hash} {A : WhirHashOracle} {x : Public} {b : Packet} {out : Issue}

theorem supported (ok : issue A H x b = some out) : Supported H A x b out := by
  obtain ⟨_,_,issued⟩ := run ok
  obtain ⟨cap,read,baseOk,_⟩ := (issue_iff ..).mp ok
  obtain ⟨s,count,work,low,stable⟩ := QuadRoot.supported baseOk
  let n := if out.checked.header.nv = 30 then 1024 else 2048
  let seedAddr := address out.statement issued.live
  let full := insert seedAddr (s ∪ lanes out.challenge n)
  have size : n ≤ 2048 := by unfold n; split <;> decide
  have bounds := costs s out.challenge n seedAddr (seed_blocks out.statement issued.live)
  refine ⟨full,bounds.1.trans ?_,bounds.2.trans ?_,?_,?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add count size) 1
  · exact Nat.add_le_add_left (Nat.add_le_add work size) 12
  · intro smaller
    obtain ⟨inputs,compressions⟩ := low smaller
    have short : n ≤ 1024 := by simp [n,smaller]
    exact ⟨bounds.1.trans (Nat.add_le_add_right (Nat.add_le_add inputs short) 1),
      bounds.2.trans (Nat.add_le_add_left (Nat.add_le_add compressions short) 12)⟩
  · intro G same
    constructor
    · apply (issue_iff ..).mpr
      have saved := same seedAddr (Finset.mem_insert_self _ _)
      refine ⟨cap,read,stable G (fun q hq =>
        same q (Finset.mem_insert_of_mem (Finset.mem_union_left _ hq))),?_⟩
      rw [oracle,dite_eq_left issued.live]
      exact issued.challenge.trans (congrArg toP3Digest saved.symm)
    · intro i hi
      have lane := lanes_mem out.challenge (n := n) i hi
      exact congrArg QuadShell.draw (same _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ lane)))

end Cryptix.CertiAkita.QuadFold
