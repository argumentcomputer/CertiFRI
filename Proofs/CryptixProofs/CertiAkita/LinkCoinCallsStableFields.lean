import CryptixProofs.CertiAkita.LinkCoinCalls

/-!
# Agreement on the selected header and sign addresses

Only the selected sign coordinates must agree. At nv30 the oracle
can differ on the unused half of each bank. The five Goldilocks
coordinates and the three post-report draws use their entire trial
rows, including all possible failed trials.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin.Calls

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open LinkDigest (toDigest place)
open LinkPath (Hash)
open LinkWire (Transcript)

variable {H H' : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
  {t : Transcript} (h : Receipt H nv ctx root air wire t)
  (same : ∀ q ∈ support h, H' q = H q)

include same

theorem seed_stable :
    LinkGame.seed? (H' ∘ place) ctx root air t.nonce = some t.seed := by
  have valid : ctx.size = 280 ∧ air.size ≤ 2^20 ∧ t.nonce < 16 :=
    ⟨h.ctxSize,h.airBound,h.work⟩
  rw [LinkGame.seed?,dite_eq_left valid]
  change some (toP3Digest (H' (parent (.start (startKey h))))) = some t.seed
  rw [same _ (covered h).seed,(boundaries h).1]
  exact congrArg some (toP3Digest_ofP3Digest t.seed)

theorem bind_stable :
    LinkGame.bind? (H' ∘ place) t.seed wire = some t.state0 := by
  rw [LinkGame.bind?,dite_eq_left h.bindSize]
  change some (toP3Digest (H' (parent (.bind (bindKey h))))) = some t.state0
  rw [same _ (covered h).bind,(boundaries h).2.1]
  exact congrArg some (toP3Digest_ofP3Digest t.state0)

theorem session_stable :
    (fields H').session root t.finalState = t.session := by
  change toP3Digest (H' (sessionPlace root t.finalState)) = _
  rw [same _ (covered h).session]
  exact (boundaries h).2.2.2

theorem gold_stable :
    goldStream.view H' (toDigest t.seed) = goldStream.view H (toDigest t.seed) := by
  funext i
  let j : Fin 5 := ⟨i.val/16,by omega⟩
  let k : Fin 16 := ⟨i.val%16,by omega⟩
  have idx : goldIndex j k = i := Fin.ext (by simp only [goldIndex,j,k]; omega)
  have query := (covered h).gold j k
  rw [idx] at query
  exact same _ query

theorem post_stable :
    postStream.view H' (toDigest t.state0) = postStream.view H (toDigest t.state0) := by
  funext i
  let j : Fin 3 := ⟨i.val/16,by omega⟩
  let k : Fin 16 := ⟨i.val%16,by omega⟩
  have idx : postIndex j k = i := Fin.ext (by simp only [postIndex,j,k]; omega)
  have query := (covered h).post j k
  rw [idx] at query
  exact same _ query

attribute [local irreducible] gold post LinkWire.draw? LinkWire.gold?

theorem gold_field_stable : (fields H').gold t.seed = (fields H).gold t.seed := by
  funext i
  simp only [fields,gold_stable h same]

theorem draw_field_stable : (fields H').draw t.state0 = (fields H).draw t.state0 := by
  funext i
  simp only [fields,post_stable h same]

theorem probes_stable :
    probes (signStream.view H') t = probes (signStream.view H) t := by
  have sel : t.nv = 30 ∨ t.nv = 32 := by rw [h.nv_eq]; exact h.selected
  have size := sign_width sel
  have bit (side : Bool) (i : Fin (2^(t.nv/2))) (k : Fin 704) :
      signAt (signStream.view H' (toDigest t.seed)) side (Fin.castLE size i) k =
      signAt (signStream.view H (toDigest t.seed)) side (Fin.castLE size i) k := by
    have bound : (Fin.castLE size i).val < 2^(nv/2) := by
      rw [← h.nv_eq]
      exact i.isLt
    have query := (covered h).sign side (Fin.castLE size i) bound (block k)
    exact congrArg (fun d => unpackBits d (within k)) (same _ query)
  rw [probes,probes,takeSigns_eq size,takeSigns_eq size]
  funext k
  exact Prod.ext (funext fun i => bit false i k) (funext fun i => bit true i k)

end Cryptix.CertiAkita.LinkCoin.Calls
