import CryptixProofs.CertiAkita.QuadRootCodec
import CryptixProofs.CertiAkita.QuadCalls

/-!
# Complete digest support including the p275 commitment root

The successful key is fixed by the public packet bytes. Adding its
address to the seven-domain support preserves both the root check
and the full linked request under every agreeing ambient oracle.
The count includes all 7 compression blocks of the root call.
The AIR oracle remains fixed and the PCS opening is still a request.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadRoot

open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Space)
open LinkPath (Hash)
open LinkCoin.Calls (blocks)
open QuadPath (channel)
open QuadKernel (Checked)
open WideAir (Public)

def Supported (H : Hash) (A : WhirHashOracle) (x : Public) (b : Packet)
    (o : OuterAirTransparentResult) (c : Checked) : Prop :=
  ∃ s : Finset Space, s.card ≤ 262295 ∧ (∑ z ∈ s, blocks z) ≤ 270668 ∧
    (c.header.nv = 30 → s.card ≤ 131219 ∧ (∑ z ∈ s, blocks z) ≤ 139590) ∧
    ∀ G : Hash, (∀ q ∈ s, G q = H q) →
      reduceWith A (oracle G) (channel G) x b = some (o,c)

private theorem insert_blocks (k : Key) (s : Finset Space) :
    (∑ z ∈ insert (address k) s, blocks z) ≤ 7 + ∑ z ∈ s, blocks z := by
  by_cases old : address k ∈ s
  · rw [Finset.insert_eq_of_mem old]
    exact Nat.le_add_left _ _
  · exact le_of_eq (by rw [Finset.sum_insert old,root_blocks])

variable {H : Hash} {A : WhirHashOracle} {x : Public} {b : Packet}
    {o : OuterAirTransparentResult} {c : Checked}

theorem supported_with_root (ok : reduceWith A (oracle H) (channel H) x b = some (o,c)) :
    ∃ (k : Key) (s : Finset Space), b.key? = some k ∧ address k ∈ s ∧
      s.card ≤ 262295 ∧ (∑ z ∈ s, blocks z) ≤ 270668 ∧
      (c.header.nv = 30 → s.card ≤ 131219 ∧ (∑ z ∈ s, blocks z) ≤ 139590) ∧
      ∀ G : Hash, (∀ q ∈ s, G q = H q) →
        reduceWith A (oracle G) (channel G) x b = some (o,c) := by
  obtain ⟨⟨k,key,root⟩,linked⟩ := (reduce_iff ..).mp ok
  obtain ⟨s,count,work,small,stable⟩ := QuadCalls.supported linked
  have len := Finset.card_insert_le (address k) s
  have compress := insert_blocks k s
  refine ⟨k,insert (address k) s,key,Finset.mem_insert_self _ _,?_,?_,?_,?_⟩
  · exact len.trans (Nat.add_le_add_right count 1)
  · exact compress.trans (Nat.add_le_add_left work 7)
  · intro low
    obtain ⟨fewer,cheaper⟩ := small low
    exact ⟨len.trans (Nat.add_le_add_right fewer 1),compress.trans (Nat.add_le_add_left cheaper 7)⟩
  · intro G same
    have sameRoot : oracle G k = oracle H k :=
      congrArg toP3Digest (same _ (Finset.mem_insert_self _ _))
    apply (reduce_iff ..).mpr
    refine ⟨⟨k,key,?_⟩,stable G (fun q hq => same q (Finset.mem_insert_of_mem hq))⟩
    rw [sameRoot]
    exact root

theorem supported (ok : reduceWith A (oracle H) (channel H) x b = some (o,c)) :
    Supported H A x b o c := by
  obtain ⟨_,s,_,_,budget⟩ := supported_with_root ok
  exact ⟨s,budget⟩

end Cryptix.CertiAkita.QuadRoot
