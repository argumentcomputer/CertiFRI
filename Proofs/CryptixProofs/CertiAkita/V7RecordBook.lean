import CryptixProofs.CertiAkita.V7RecordPath

/-!
# Reading the actual parent keys with the scalar-to-vector simulator

A measured attempt and the side table fix every next-message
function. At evaluation time each receives only the previous digest.
Missing attempts and indices receive a total path of the same length.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)
variable (sys : System5) (extra : ℕ) (vk : Digest64) (outside : Table)
    (k : Fin 33) (G : Side sys extra (target k)) (a : Sponge.Attempt) (hdr : Header) (π : Shard)

def initial : Chain.Steps (Parent sys extra) :=
  [PrefixChain.first sys extra vk a,PrefixChain.second sys extra a,
    PrefixChain.third sys extra outside _ G,PrefixChain.fourth sys extra outside a _ G,
    PrefixChain.fifth sys extra a,sixth sys extra a π]

def steps : Chain.Steps (Parent sys extra) :=
  initial sys extra vk outside k G a π ++ (List.range k.val).map (commit sys extra π) ++
    [finish sys extra hdr π k.val]

theorem steps_length :
    (steps sys extra vk outside k G a hdr π).length = 7+k.val := by
  simp only [steps,List.length_append,List.length_map,List.length_range,initial,List.length_cons,
    List.length_nil]
  omega

theorem copies : Chain.copied (prev sys extra) (steps sys extra vk outside k G a hdr π) := by
  intro g mem d
  simp only [steps,List.mem_append,List.mem_map,initial,List.mem_cons,List.not_mem_nil,
    or_false] at mem
  rcases mem with ((rfl|rfl|rfl|rfl|rfl|rfl)|⟨i,_,rfl⟩)|rfl <;> exact put_prev ..

theorem book_append {M : Type} {t : ℕ} (F : Chain.Oracle M t) (x y : Chain.Steps M)
    (ms : List M) (d : Reply) :
    Chain.book F (x ++ y) ms d =
      Chain.book F y (Chain.book F x ms d).1 (Chain.book F x ms d).2 := by
  induction x generalizing ms d with
  | nil => rfl
  | cons g x ih => rw [List.cons_append,Chain.book,Chain.book,ih]

namespace Witness

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {k : Fin 33} {G : Side sys extra (target k)}
  (u : Witness sys extra b vk outside k G)

theorem start :
    Chain.book u.F (initial sys extra vk outside k G u.a u.π)
      [] (G (seed sys extra (target k))) = (u.head,ofP3Digest (u.digest 0)) := by
  have same : ofP3Digest (u.digest 0) = u.F (.inl u.x6) :=
    ofP3Digest_toP3Digest _
  rw [same]
  rfl

theorem middle {n : ℕ} (hn : n ≤ k.val) :
    Chain.book u.F ((List.range n).map (commit sys extra u.π)) u.head (ofP3Digest (u.digest 0)) =
      (u.entries n ++ u.head,ofP3Digest (u.digest n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,book_append,ih (by omega)]
    simp only [List.map_singleton,Chain.book,entries,List.range_succ,List.map_append,
      List.reverse_append,List.reverse_singleton,List.cons_append]
    rw [u.next hn]
    rfl

theorem recorded :
    Chain.book u.F (steps sys extra vk outside k G u.a u.hdr u.π)
      [] (G (seed sys extra (target k))) = (u.log,u.F (.inl u.endKey)) := by
  rw [steps,book_append,book_append,u.start]
  dsimp only
  rw [u.middle le_rfl]
  rfl

end Witness
end Cryptix.CertiAkita.V7.Recovery
