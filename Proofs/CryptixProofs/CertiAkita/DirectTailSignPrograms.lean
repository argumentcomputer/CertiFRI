import CryptixProofs.CertiAkita.DirectTailSignStream
import CryptixProofs.CertiAkita.DirectTailSignRowsLists
import CryptixProofs.CertiAkita.DirectTailSignRowsCheck
import CryptixProofs.CertiAkita.DirectTailSignMachine
import CryptixProofs.CertiAkita.DirectTailLanesRead

/-!
# Bounded oracle checks of the third signed fold

One observation reconstructs the tail header and its live signed
tape, then scans the four predecessor and response rows. A pair
reconstructs both headers on the primary table only. Distinct seed
inputs yield their full digest record. Identical inputs select the
scan of the two predecessor vectors and opening paths.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (F)
open TraceLine (Hash)
open Product.Physical
open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)
open Replay (Route)
open OracleReplay (trace)

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (v u : W → Array F)

variable {H : Hash} {G : Pair.Joint} {w t : W} {h k : Header}

theorem select_hit (ok : r.pick H w = some ⟨h,r.proof w⟩) :
    (selectHeader r.front (r.input w) (r.proof w)).run H = some h := by
  rw [selectHeader_exact,← Route.pick,ok]
  rfl

def one : OneProgram W := fun w =>
  andThen? (selectHeader r.front (r.input w) (r.proof w)) fun h =>
    (readTape h).bind fun table =>
      .pure (Pair.normalize ((soloRows x.profile s (v w) (u w)
        (fun i => table[i]!)).find? (verifyRow x.profile s)))

theorem one_queries (w : W) : (one r x s v u w).QueryBound 1569 := by
  refine bound_next (m:=70) (selectHeader_bound ..) fun a => ?_
  have room : blocks a.a+1 ≤ 70 := by cases a.a <;> decide +kernel
  exact ((readTape_bound a).mono room).bind (m:=0) (fun _ => trivial)

theorem one_run (ok : r.pick H w = some ⟨h,r.proof w⟩) :
    (one r x s v u w).run H =
      Pair.normalize ((soloRows x.profile s (v w) (u w) (cachedTape H h)).find?
        (verifyRow x.profile s)) := by
  simp only [one,run_next,select_hit r ok,Option.bind_some,
    OracleComp.run_bind,OracleComp.run_pure]
  rfl

theorem solo_cached (a : Profile) (s v u : Array F) (H : Hash) (h : Header)
    (profile : h.a = a) :
    soloRows a s v u (cachedTape H h) = soloRows a s v u (tape H h) := by
  subst a
  have eq : laneValues h.a (cachedTape H h) = laneValues h.a (tape H h) := by
    funext b
    rw [laneValues,laneValues,cachedTape_live H h b.val b.isLt]
  simp only [soloRows,signedResponse,eq]

theorem one_run_live (ok : r.pick H w = some ⟨h,r.proof w⟩) (profile : h.a = x.profile) :
    (one r x s v u w).run H =
      Pair.normalize ((soloRows x.profile s (v w) (u w) (tape H h)).find?
        (verifyRow x.profile s)) := by
  rw [one_run r x s v u ok,solo_cached _ _ _ _ H h profile]

def onPrimary (w t : W) : Program Pair.Output :=
  andThen? (selectHeader r.front (r.input w) (r.proof w)) fun h =>
    andThen? (selectHeader r.front (r.input t) (r.proof t)) fun k =>
      .pure (if seedMessage h ≠ seedMessage k then
        some (.digest "IX.Akita.PFold03".toUTF8 (seedMessage h) (seedMessage k))
      else Pair.normalize ((twinRows x.profile s (v w) (u w) (v t) (u t)).find?
        (verifyRow x.profile s)))

def two : TwoProgram W := fun w t => Pair.primary (onPrimary r x s v u w t)

theorem two_queries (w t : W) : (two r x s v u w t).QueryBound 2998 :=
  Pair.primary_bound _ _
    (bound_next (selectHeader_bound ..) fun _ =>
      bound_next (m:=0) (selectHeader_bound ..) fun _ => by trivial)

theorem two_run (left : r.pick (Pair.original G) w = some ⟨h,r.proof w⟩)
    (right : r.pick (Pair.original G) t = some ⟨k,r.proof t⟩) :
    (two r x s v u w t).run G =
      if seedMessage h ≠ seedMessage k then
        some (.digest "IX.Akita.PFold03".toUTF8 (seedMessage h) (seedMessage k))
      else Pair.normalize ((twinRows x.profile s (v w) (u w) (v t) (u t)).find?
        (verifyRow x.profile s)) := by
  simp only [two,Pair.primary_run,onPrimary,run_next,select_hit r left,
    select_hit r right,Option.bind_some,OracleComp.run_pure]

end Cryptix.CertiAkita.Direct.Tail.Sign
