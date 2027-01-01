import CryptixProofs.CertiAkita.DirectControlDigestEvidence

/-!
# Registered reply pairs and the physical seed comparison

Replacing a PLane03 answer cannot change either header reconstruction.
Both seed queries are consequently reads of the original physical
oracle. The implication below is conditional on the supplied observed
records. It does not presume that any continuation accepts.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Digest

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Product.Physical
open QuadField (F)
open LinkDigest (Space)
open TraceLine (Hash)
open Direct.Tail (Header seedAddress seedMessage parsed_seed_room)
open Direct.Tail.Replay (Route)
open Direct.Tail.Sign (select_hit pick_equiv sameDigest atSeed)
open DigitCheck (run_next limit)
open Fork.Tail (Index Output Replies replace replace_off Observed collision pack)

variable {W : Type} (r : Route W)

def entry (H : Hash) (h : Header) (room : (seedMessage h).size ≤ limit) : Entry :=
  ⟨seedAddress h room,rfl,H (seedAddress h room)⟩

theorem picked {H : Hash} {h : Header} {w : W}
    (ok : r.pick H w = some ⟨h,r.proof w⟩) (room : (seedMessage h).size ≤ limit) :
    (fetch r w).run H = some (entry H h room) := by
  rw [fetch,run_next,select_hit r ok,Option.bind_some,readSeed,dite_eq_left room,
    OracleComp.run_queryBind,OracleComp.run_pure]
  rfl

theorem header_unchanged {a : Profile} (H : Hash) (w : W) (d : Digest64)
    (i : Index a) (y : Digest64) :
    r.pick H w = r.pick (replace H d i y) w := by
  apply pick_equiv
  intro z off
  exact (replace_off H d i y (fun eq => off (congrArg Space.personal eq))).symm

theorem entry_agreement {H : Hash} {h k : Header} (hit : collision H h k)
    (lh : (seedMessage h).size ≤ limit) (lk : (seedMessage k).size ≤ limit) :
    (entry H h lh).site.message ≠ (entry H k lk).site.message ∧
    (entry H h lh).answer = (entry H k lk).answer := by
  obtain ⟨l,t,ltag,ttag,ne,same,out⟩ := hit
  have words := Pair.Output.digest.inj (Option.some.inj out)
  have eqL : l = seedAddress h lh :=
    Space.label_injective (Prod.ext ltag words.2.1.symm)
  have eqT : t = seedAddress k lk :=
    Space.label_injective (Prod.ext ttag words.2.2.symm)
  subst l
  subst t
  exact ⟨ne,same⟩

theorem retained_mem {a : Profile} (zs : Replies W a) (i : Index a) :
    (zs i).2 ∈ retained a zs :=
  List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

variable (x : Input) (s : Array F) (read : W → Array F)

theorem correct_at (H : Hash) (d : Digest64) (w : W) (zs : Replies W x.profile)
    (hit : ∃ i : Index x.profile, ∃ h k, Observed r x s read w H h ∧
      Observed r x s read (zs i).2 (replace H d i (zs i).1) k ∧ collision H h k) :
    sameDigest H ((program r x.profile (pack x.profile d H w zs)).run H) := by
  obtain ⟨i,h,k,⟨_,left,_⟩,⟨_,right,_⟩,same⟩ := hit
  have primary := (header_unchanged r H (zs i).2 d i (zs i).1).trans right.picked
  have lh := parsed_seed_room left.header
  have lk := parsed_seed_room right.header
  have verified := entry_agreement same lh lk
  exact complete r x.profile (pack x.profile d H w zs) H
    (picked r left.picked lh) (retained_mem zs i) (picked r primary lk) verified.1 verified.2

theorem correct (H : Hash) (w : W) (zs : Replies W x.profile)
    (hit : ∃ i : Index x.profile, ∃ h k, Observed r x s read w H h ∧
      Observed r x s read (zs i).2 (replace H (atSeed r w H) i (zs i).1) k ∧
      collision H h k) :
    sameDigest H ((program r x.profile (pack x.profile (atSeed r w H) H w zs)).run H) :=
  correct_at r x s read H (atSeed r w H) w zs hit

end Cryptix.CertiAkita.Direct.Control.Digest
