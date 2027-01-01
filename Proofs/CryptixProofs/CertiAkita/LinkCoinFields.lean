import CryptixProofs.CertiAkita.LinkCoinSpace
import CryptixProofs.CertiAkita.LinkGame

/-!
# A single hash function for all linked field draws and the session

A transcript only calls the first five Goldilocks coordinates and
the first three batching coordinates. The fallback outside those
ranges is the original function so that equality at the concrete
hash is extensional, including the behavior on failed samplers.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toBytes_ofP3Digest toP3Digest_ofP3Digest)
open LinkDigest (Space toDigest blake concrete concrete_eq payload put put_size)
open LinkPath (Hash)
open Fp128 (le)

def sessionPlace (r d : P3.Digest64) : Space :=
  ⟨"IX.Akita.LOpen01".toUTF8,payload [r.toBytes,d.toBytes],rfl,by
    change (put (put .empty r.toBytes) d.toBytes).size ≤ _
    rw [put_size,put_size,P3.Digest64.toBytes_size,P3.Digest64.toBytes_size,
      ByteArray.size_empty]
    decide⟩

def fields (H : Hash) : LinkGame.Fields where
  gold seed i := if hi : i < 5 then gold (goldStream.view H (toDigest seed)) ⟨i,hi⟩
    else LinkWire.gold? seed i
  draw state i := if hi : i < 3 then post (postStream.view H (toDigest state)) ⟨i,hi⟩
    else LinkWire.draw? state i
  session root state := toP3Digest (H (sessionPlace root state))

private theorem tag_open : code "IX.Akita.LOpen01".toUTF8 = 270 := by decide +kernel

theorem session_code (r d : P3.Digest64) : tagCode (sessionPlace r d) = 270 :=
  tag_open

theorem session_inj {r d r' d' : P3.Digest64} (h : sessionPlace r d = sessionPlace r' d') :
    r = r' ∧ d = d' := by
  have msg := congrArg Space.message h
  change put (put .empty r.toBytes) d.toBytes =
    put (put .empty r'.toBytes) d'.toBytes at msg
  obtain ⟨a,e⟩ := LinkDigest.put_inj msg (.inr (by simp only [P3.Digest64.toBytes_size]))
  obtain ⟨_,b⟩ := LinkDigest.put_inj a (.inl rfl)
  have inj {x y : P3.Digest64} (eq : x.toBytes = y.toBytes) : x = y := by
    apply Cryptix.CertiBlake2b.P3Bridge.ofP3Digest_injective
    apply Digest64.toBytes_injective
    rw [toBytes_ofP3Digest,toBytes_ofP3Digest,eq]
  exact ⟨inj b,inj e⟩

private theorem by_label {p : Space} (s : String) (xs : List ByteArray)
    (h : p.label = (s.toUTF8,payload xs)) : blake p = toDigest (WideAir.hashParts s xs) := by
  change concrete p.label = _
  rw [h,concrete_eq]

attribute [local irreducible] LinkWire.gold? LinkWire.draw? WideAir.hashParts blake
  LinkDigest.concrete gold post

theorem gold_blake (seed : P3.Digest64) :
    MatchesGold (goldStream.view blake (toDigest seed)) seed := by
  intro j i
  apply by_label (p := goldPlace (toDigest seed) (goldIndex j i)) "IX.Akita.LGold01"
  rw [gold_index,counter,toBytes_ofP3Digest]

theorem post_blake (d : P3.Digest64) (j : Fin 3) :
    post (postStream.view blake (toDigest d)) j = LinkWire.draw? d j.val := by
  apply post_concrete
  intro i
  apply by_label (p := postPlace (toDigest d) (postIndex j i)) "IX.Akita.LDraw01"
  rw [post_index,counter,toBytes_ofP3Digest]

theorem session_blake (r d : P3.Digest64) :
    toP3Digest (blake (sessionPlace r d)) = LinkWire.sessionHash r d := by
  rw [by_label (p := sessionPlace r d) "IX.Akita.LOpen01" [r.toBytes,d.toBytes] rfl,
    toP3Digest_ofP3Digest]
  rfl

theorem fields_blake : fields blake = LinkGame.nativeFields := by
  rw [fields,LinkGame.nativeFields,LinkGame.Fields.mk.injEq]
  refine ⟨?_,?_,funext fun r => funext fun d => session_blake r d⟩
  · funext seed i
    split
    · next h => exact gold_concrete _ seed ⟨i,h⟩ (gold_blake seed)
    · rfl
  · funext d i
    split
    · next h => exact post_blake d ⟨i,h⟩
    · rfl

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
  {t : LinkWire.Transcript}

theorem field_gold (h : LinkGame.Receipt (H ∘ LinkDigest.place) nv ctx root air wire t
    (fields H)) : golds (goldStream.view H (toDigest t.seed)) = some t.gold := by
  have same (ns : List ℕ) (ok : ∀ i ∈ ns, i < 5) :
      ns.mapM (fun i => if hi : i < 5 then
        gold (goldStream.view H (toDigest t.seed)) ⟨i,hi⟩ else none) =
      ns.mapM ((fields H).gold t.seed) := by
    induction ns with
    | nil => rfl
    | cons i ns ih =>
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
      rw [List.mapM_cons,List.mapM_cons,ih rest,dite_eq_left first]
      have hit := show (fields H).gold t.seed i =
          gold (goldStream.view H (toDigest t.seed)) ⟨i,first⟩ from
        dite_eq_left first
      rw [hit]
  have matched := h.gold
  unfold LinkWire.componentCount at matched
  rw [golds_eq_map,same _ (fun _ hi => List.mem_range.mp hi),matched]
  exact congrArg some Array.toArray_toList

theorem field_draw (H : Hash) (d : P3.Digest64) (i : Fin 3) :
    (fields H).draw d i.val = post (postStream.view H (toDigest d)) i :=
  dite_eq_left i.isLt

end Cryptix.CertiAkita.LinkCoin
