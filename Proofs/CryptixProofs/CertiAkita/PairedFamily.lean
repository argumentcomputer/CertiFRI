import CryptixProofs.CertiAkita.SeparationDense
import CryptixProofs.CertiAkita.PairedStandard

/-!
# Paired openings chosen with the public statement

Every quantum query can address any statement, AIR stage, ticket and
lane. The statement label is present in both domains. The context and
reference grid assigned to a label are fixed before the experiment.
The prover selects the label and packet jointly after its queries.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Family

open Fp128 OuterGkr Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open FirstFold (Setup)
open Sequence (move move_cost move_trace reanswer reanswer_cost reanswer_mem)
open scoped Classical
set_option exponentiation.threshold 512

abbrev Prefix (S : Type) := S × Key 9
abbrev Last (S : Type) := (S × Ticket) × Fin 17
abbrev Domain (S : Type) := Prefix S ⊕ Last S
abbrev Hash (S : Type) := Domain S → Digest64

variable {S W : Type}

def airCoins (H : Prefix S → Digest64) (i : S) := Work.coins (H ∘ Prod.mk i)
def last (G : Last S → Digest64) (i : S) : Coins := fun u => G ((i,u.1),u.2)

def address (i : S) : Pinned.Domain → Domain S
  | .inl k => .inl (i,k)
  | .inr (t,j) => .inr ((i,t),j)

abbrev Strategy (S W : Type) [Fintype S] [Fintype W] :=
  Qrom.Joint (Prefix S) (Last S) Digest64 W

variable (s : Setup) (ctx : S → Context) (grid : S → Grid)
  (statement : W → S) (packet : W → ByteArray)

def opening (i : S) (b : ByteArray) (H : Prefix S → Digest64) :=
  selected (airCoins H i) (ctx i) (commit s (grid i)) b

def foldEvent (w : W) (H : Prefix S → Digest64) (G : Last S → Digest64) :=
  let i := statement w
  CollisionEvent (grid i) (opening s ctx grid i (packet w) H) (last G i)

def prefixEvent (w : W) (H : Prefix S → Digest64) (_ : Last S → Digest64) :=
  let i := statement w
  Miss 9 (ctx i) (commit s (grid i)) (asTrace (grid i)) (airBytes (packet w)) (airCoins H i)

def probe (i : S) (b : ByteArray) :=
  move (Prod.mk i) (reanswer Work.filter
    (OuterAir.program 9 (ctx i) (commit s (grid i)) (airBytes b)))

def marked (k : Prefix S) (d : Digest64) :=
  mark (bindTrace 9 (ctx k.1) (commit s (grid k.1))) (asTrace (grid k.1)) k.2
    (Work.filter k.2 d)

theorem on_path (w : W) (H : Prefix S → Digest64) (G : Last S → Digest64)
    (e : prefixEvent s ctx grid statement packet w H G) :
    ∃ k d, (k,d) ∈ OracleReplay.trace H (probe s ctx grid (statement w) (packet w)) ∧
      marked s ctx grid k d := by
  obtain ⟨k,d,seen,bad⟩ := miss_mark e
  obtain ⟨y,hy,eq⟩ := reanswer_mem (H ∘ Prod.mk (statement w)) Work.filter _ seen
  subst d
  refine ⟨(statement w,k),y,?_,bad⟩
  rw [probe,move_trace]
  exact List.mem_map.mpr ⟨(k,y),hy,rfl⟩

variable [Fintype S] [DecidableEq S] [Fintype W] (base : S) (A : Strategy S W) (Q : ℕ)
include base

theorem prefix_bound :
    A.probability₂ Qrom.xor Q (prefixEvent s ctx grid statement packet) ≤ airCost Q := by
  apply A.left_bound
  intro G
  let inspect := fun u : Last S × Digest64 × W =>
    probe s ctx grid (statement u.2.2) (packet u.2.2)
  have h := Qrom.trace_bound inspect (marked s ctx grid)
    (fun _ => Work.mark_rate ..) (by positivity) (A.left Qrom.xor G) Qrom.xor
    (base,Key.blank 9) Digest64.zero Qrom.xor_blank Q (queries 9)
    (fun u H => prefixEvent s ctx grid statement packet u.2.2 H G)
    (fun _ => move_cost _ _ (reanswer_cost _ _ (OuterAir.program_cost ..)))
    (fun _ H => on_path s ctx grid statement packet _ H G)
  rw [airCost,AirBudget.information_eq]
  simpa only [AirBudget.strengthened,AirBudget.count, AirBudget.verifier, AirBudget.rate,
    Nat.add_zero, Nat.max_zero,Qrom.digest_card,Nat.cast_pow,Nat.cast_ofNat] using h

theorem fold_bound :
    A.probability₂ Qrom.xor Q (foldEvent s ctx grid statement packet) ≤ foldCost Q := by
  apply A.right_bound
  intro H
  let choose := fun u : Prefix S × Digest64 × W =>
    (statement u.2.2,opening s ctx grid (statement u.2.2) (packet u.2.2) H)
  let test := fun t : S × Ticket => hit (grid t.1) t.2
  have invol (d : Digest64) : Function.Involutive (Qrom.xor d) :=
    fun v => (Qrom.xor d).symm_apply_apply v
  refine (Qrom.vector_query_bound choose test (fun _ => hit_rate ..) (by positivity)
    (A.right Qrom.xor Q H) Qrom.xor (base,emptyTicket) Digest64.zero
    Qrom.xor_blank invol Q).trans (add_le_add le_rfl ?_)
  have hi : Function.Injective (fun d : Digest64 => fun _ : Fin 17 => d) :=
    fun _ _ h => congrFun h 0
  have card := Fintype.card_le_of_injective _ hi
  rw [Qrom.digest_card] at card
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast card)

end Cryptix.CertiAkita.OuterAir.Paired.Family
