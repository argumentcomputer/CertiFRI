import CryptixProofs.CertiAkita.AirReplay

/-!
# The public anchor of every AIR verifier query

The GKR descent, AIR check and column batching all retain the same anchor.
The invariant holds for every continuation, including early rejections.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)

private def treeScope : V2.Key → Digest64
  | .mc l .. | .sc l .. | .lo l .. | .hi l .. => l.anchor

/-- Read the public anchor from the layer or the AIR head, independently
of both the previous link and the current answer. -/
def Key.scope {n : ℕ} : Key n → Digest64
  | .tree k => treeScope k
  | .draw h .. | .sc h .. | .batch h .. => h.anchor

private def Scoped {X α : Type} (scope : X → Digest64) (a : Digest64) :
    OracleComp (fun _ : X => Digest64) α → Prop
  | .pure _ => True
  | .queryBind x g => scope x = a ∧ ∀ d, Scoped scope a (g d)

private theorem Scoped.mem {X α : Type} {scope : X → Digest64} {a : Digest64}
    {c : OracleComp (fun _ : X => Digest64) α} (h : Scoped scope a c)
    (H : X → Digest64) {x : X} {d : Digest64} (m : (x,d) ∈ OracleReplay.trace H c) :
    scope x = a := by
  induction c with
  | pure => simp [OracleReplay.trace] at m
  | queryBind y g ih =>
    rw [Scoped] at h
    rw [OracleReplay.trace, List.mem_cons] at m
    rcases m with e | m
    · exact (congrArg scope (congrArg Prod.fst e)).trans h.1
    · exact ih _ (h.2 _) m

private theorem scoped_next {X α β : Type} {scope : X → Digest64} {a : Digest64}
    (c : OracleComp (fun _ : X => Digest64) (Option α))
    (f : α → OracleComp (fun _ : X => Digest64) (Option β))
    (hc : Scoped scope a c) (hf : ∀ x, Scoped scope a (f x)) :
    Scoped scope a (c.bind fun o => match o with
      | none => .pure none
      | some x => f x) := by
  induction c with
  | pure o =>
    cases o with
    | none => trivial
    | some x => exact hf x
  | queryBind x g ih =>
    rw [Scoped] at hc
    rw [OracleComp.queryBind_bind, Scoped]
    exact ⟨hc.1, fun d => ih d (hc.2 d)⟩

private theorem scoped_tree_lift {X α : Type} {a : Digest64} (f : X → V2.Key)
    (c : OracleComp (fun _ : X => Digest64) α) (hf : ∀ x, treeScope (f x) = a) :
    Scoped treeScope a (V2.Program.lift f c) := by
  induction c with
  | pure => trivial
  | queryBind x g ih =>
    rw [V2.Program.lift, Scoped]
    exact ⟨hf x, ih⟩

private theorem scoped_fold (l : V2.Layer) (link : Digest64) (v : Ext) (c : Children)
    (lo hi : V2.Nonce) :
    Scoped treeScope l.anchor (V2.Program.foldSteps l link v c lo hi) := by
  rw [V2.Program.foldSteps, Scoped]
  refine ⟨rfl, fun _ => ?_⟩
  split
  · trivial
  · cases c with
    | two => trivial
    | four => exact ⟨rfl, fun _ => trivial⟩

private theorem scoped_layer (l : V2.Layer) (link : Digest64) (v : Node)
    (p : V2.Packet l.fan) :
    Scoped treeScope l.anchor (V2.Program.layer l link v p) := by
  rw [V2.Program.layer, Scoped]
  refine ⟨rfl, fun _ => ?_⟩
  split
  · trivial
  · refine scoped_next _ _ (scoped_tree_lift _ _ (fun _ => rfl)) ?_
    intro out
    unfold V2.Program.last
    split
    · exact scoped_fold ..
    · trivial

private theorem scoped_packet (a : Digest64) (fan : Fan) (n remain : ℕ) (b : ByteArray)
    (s : OuterGkr.State) :
    Scoped treeScope a (V2.Program.packet a fan n remain b s) := by
  unfold V2.Program.packet
  split
  · split
    · trivial
    · exact scoped_layer _ _ _ _
  · trivial

private theorem scoped_walk (a : Digest64) (s : OuterGkr.State) (b : ByteArray) (n k : ℕ) :
    Scoped treeScope a (V2.Program.walk a s b n k) := by
  induction n using OuterLogUp.layerWidths.induct generalizing k with
  | case1 => trivial
  | case2 => exact scoped_packet _ _ _ _ _ _
  | case3 d ih =>
    rw [V2.Program.walk]
    exact scoped_next _ _ (ih _) (fun _ => scoped_packet ..)

private theorem scoped_tree (ctx : Context) (bits : ℕ) (b : ByteArray) :
    Scoped treeScope ctx.anchor (V2.program ctx bits b) := by
  unfold V2.program
  split
  · trivial
  · exact scoped_walk ..

variable {n : ℕ}

private theorem scoped_lift {X α : Type} {a : Digest64} (f : X → Key n)
    (c : OracleComp (fun _ : X => Digest64) α)
    (h : Scoped (fun x => (f x).scope) a c) : Scoped Key.scope a (Program.lift f c) := by
  induction c with
  | pure => trivial
  | queryBind x g ih =>
    rw [Scoped] at h
    rw [Program.lift, Scoped]
    exact ⟨h.1, fun d => ih d (h.2 d)⟩

private theorem scoped_const {X α : Type} (a : Digest64)
    (c : OracleComp (fun _ : X => Digest64) α) : Scoped (fun _ => a) a c := by
  induction c with
  | pure => trivial
  | queryBind x g ih => exact ⟨rfl, ih⟩

private theorem scoped_draw (h : Head n) (p : Packet) (c : Cursor) :
    Scoped Key.scope h.anchor (Program.draw h p c) := by
  unfold Program.draw
  split
  · split
    · trivial
    · exact ⟨rfl, fun _ => trivial⟩
  · trivial

private theorem scoped_weights (h : Head n) (p : Packet) (k : ℕ) (c : Cursor) :
    Scoped Key.scope h.anchor (Program.weights h p k c) := by
  induction k generalizing c with
  | zero => trivial
  | succ k ih =>
    rw [Program.weights]
    exact scoped_next _ _ (scoped_draw ..) (fun _ => ih _)

private theorem scoped_chain (ctx : Context) (h : Head n) (p : Packet) (c : Cursor) :
    Scoped Key.scope h.anchor (Program.chain ctx h p c) := by
  unfold Program.chain
  split
  · refine scoped_next _ _ (scoped_draw ..) (fun _ => ?_)
    refine scoped_next _ _ (scoped_lift _ _ (scoped_const ..)) ?_
    intro out
    unfold Program.batch
    split
    · exact ⟨rfl, fun _ => trivial⟩
    · trivial
  · trivial

private theorem scoped_after (n : ℕ) (ctx : Context) (p : Packet) (s : OuterGkr.State) :
    Scoped Key.scope ctx.anchor (Program.after n ctx p s) := by
  unfold Program.after
  split
  · rename_i size
    let h : Head n := ⟨ctx.anchor, s, size⟩
    exact scoped_next _ _ (scoped_weights h p n _) (scoped_chain ctx h p)
  · trivial

/-- Every query made before or during rejection, as well as each query
in a successful transcript, carries the anchor of the committed trace. -/
theorem program_scope (H : Oracle n) (ctx : Context) (cm : Commitment) (b : ByteArray)
    {k : Key n} {d : Digest64} (mem : (k,d) ∈ OracleReplay.trace H (program n ctx cm b)) :
    k.scope = (bindTrace n ctx cm).anchor := by
  refine Scoped.mem ?_ H mem
  unfold program
  split
  · trivial
  · exact scoped_next _ _ (scoped_lift _ _ (scoped_tree ..)) (fun _ => scoped_after ..)

end Cryptix.CertiAkita.OuterAir
