import CryptixProofs.CertiAkita.QuadHeaderData
import CryptixProofs.CertiAkita.LinkCoinCallsBlocks

/-!
# Counting the address slots that determine a successful link

The certificate lists possible queries including all eighty
Goldilocks trials. Its cost counts unkeyed BLAKE2b compression
blocks with multiplicity. No prover nonce search is included.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadCalls

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open LinkDigest (Space toDigest)
open LinkPath (Hash)
open LinkCoin.Calls (blocks)
open QuadPath (channel parent drawPlace)
open QuadWire (Header Progress)

def Access (H : Hash) (n k : ℕ) (P : Hash → Prop) :=
  ∃ xs : List Space, xs.length = n ∧ (xs.map blocks).sum = k ∧
    ∀ G : Hash, (∀ q ∈ xs, G q = H q) → P G

variable {H : Hash} {n k m l : ℕ} {P R : Hash → Prop}

theorem Access.and (hp : Access H n k P) (hr : Access H m l R) :
    Access H (n+m) (k+l) (fun G => P G ∧ R G) := by
  obtain ⟨xs,nx,kx,px⟩ := hp
  obtain ⟨ys,ny,ky,ry⟩ := hr
  refine ⟨xs++ys,by rw [List.length_append,nx,ny],?_,?_⟩
  · rw [List.map_append,List.sum_append,kx,ky]
  · exact fun G agree => ⟨px G (fun q mem => agree q (List.mem_append_left _ mem)),
      ry G (fun q mem => agree q (List.mem_append_right _ mem))⟩

theorem Access.map (hp : Access H n k P) (f : ∀ G, P G → R G) : Access H n k R := by
  obtain ⟨xs,len,work,stable⟩ := hp
  exact ⟨xs,len,work,fun G agree => f G (stable G agree)⟩

theorem single (H : Hash) (q : Space) (k : ℕ) (cost : blocks q = k) :
    Access H 1 k (fun G => G q = H q) :=
  ⟨[q],rfl,by simp [cost],fun _ same => same _ (List.mem_singleton_self _)⟩

theorem row (H : Hash) (n : ℕ) (qs : Fin n → Space) (cost : ∀ i, blocks (qs i) = 1) :
    Access H n n (fun G => ∀ i, G (qs i) = H (qs i)) := by
  refine ⟨List.ofFn qs,List.length_ofFn,?_,fun _ agree i =>
    agree _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩
  rw [List.map_ofFn,show blocks ∘ qs = fun _ => 1 from funext cost,List.ofFn_const]
  simp

variable {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64} {t : Header}
    (h : QuadHeader.Receipt H nv ctx root air wire t)

theorem seed (h : QuadHeader.Receipt H nv ctx root air wire t) :
    Access H 1 ((379+air.size)/128+1) (fun G => (channel G).seed ctx root air t.nonce = t.seed) := by
  have cost : blocks (parent (.start h.startKey)) = (379+air.size)/128 + 1 := by
    rw [blocks,parent,(LinkDigest.place_width _).2,LinkDigest.messageBytes]
    change (380 + air.size - 1) / 128 + 1 = _
    omega
  refine (single H _ _ cost).map ?_
  intro G same
  rw [QuadPath.channel_seed G ctx root air _ h.ctxSize h.airBound h.work]
  change toP3Digest (G (parent (.start h.startKey))) = _
  rw [same,← h.seed]
  exact toP3Digest_ofP3Digest _

theorem bind (h : QuadHeader.Receipt H nv ctx root air wire t) :
    Access H 1 141 (fun G =>
      (channel G).bind t.seed (wire.extract 4 QuadWire.first) = t.state) := by
  have cost : blocks (parent (.bind h.bindKey)) = 141 := by
    rw [blocks,QuadPath.bind_message,QuadPath.bind_size]
  refine (single H _ _ cost).map ?_
  intro G same
  rw [QuadPath.channel_bind _ _ _ h.bindSize]
  change toP3Digest (G (parent (.bind h.bindKey))) = _
  rw [same,← h.state]
  exact toP3Digest_ofP3Digest _

theorem gold (H : Hash) (d : P3.Digest64) :
    Access H 80 80 (fun G => (channel G).gold d = (channel H).gold d) := by
  have one (i : Fin 80) : blocks (LinkCoin.goldPlace (toDigest d) i) = 1 := by
    change ((LinkCoin.counter (toDigest d) (i.val/16) (i.val%16)).size - 1) / 128 + 1 = 1
    rw [LinkCoin.counter_size]
  refine (row H 80 _ one).map ?_
  intro G hit
  have gold : LinkCoin.goldStream.view G (toDigest d) =
      LinkCoin.goldStream.view H (toDigest d) := funext hit
  funext i
  simp only [QuadPath.channel_gold,LinkCoin.fields,gold]

theorem draw_blocks (d : Digest64) (i : ℕ) : blocks (drawPlace d i) = 1 := by
  rw [blocks,QuadPath.draw_message,LinkCoin.counter_size]

theorem post (H : Hash) (d : P3.Digest64) :
    Access H 3 3 (fun G => QuadPath.postView G (toDigest d) = QuadPath.postView H (toDigest d)) :=
  (row H 3 (fun i => drawPlace (toDigest d) i.val) (fun _ => draw_blocks ..)).map
    (fun _ agree => funext agree)

theorem session (H : Hash) (r d : P3.Digest64) :
    Access H 1 2 (fun G => (channel G).session r d = (channel H).session r d) := by
  have cost : blocks (QuadPath.sessionPlace r d) = 2 := by
    change ((LinkDigest.put (LinkDigest.put .empty r.toBytes) d.toBytes).size - 1) / 128 + 1 = 2
    rw [LinkDigest.put_size,LinkDigest.put_size,P3.Digest64.toBytes_size,
      P3.Digest64.toBytes_size,ByteArray.size_empty]
  exact (single H _ _ cost).map fun _ eq => congrArg toP3Digest eq

end Cryptix.CertiAkita.QuadCalls
