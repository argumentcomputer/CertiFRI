import CryptixProofs.CertiAkita.AirMarks

/-!
# Authenticating the GKR leaf through the original packed trace

Work backwards from a correct opening. The column draw ensures that
all 32 targets are right. The AIR sum-check gives the weighted Boolean
sum. The mixing and row tests then recover the original GKR leaf and
every arithmetic constraint. The tree reduction recovers the signed
rational boundary with the original denominator.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {n : ℕ}

def Valid (n : ℕ) (ctx : Context) (cm : Commitment) (t : Trace) (b : ByteArray) : Prop :=
  GatesOK n t ∧ ∃ p, parse? n b = some p ∧
    V2.LogUpOK (bindTrace n ctx cm) (n+5) (groups n t) p.tree

namespace Clean

variable {ctx : Context} {t : Trace} {H : Oracle n} {req : Request}
  {h : Head n} {p : Packet} {ys : List Ext} {lam : Ext}

theorem batch {out : OuterRound.Result}
    (clean : Clean ctx t H (Program.batch ctx h p ys lam out))
    (run : (Program.batch ctx h p ys lam out).run H = some req)
    (correct : req.value = eval req.point (packed n t)) :
    out.value = summand ctx h ys lam t out.point := by
  unfold Program.batch at clean run
  split at run
  · next ok =>
    rw [dite_eq_left ok] at clean
    let k := Key.batch h out.link out.point ok.1 p.targets p.width p.nonce
    have no := clean k (H k) List.mem_cons_self
    change finish p out (H k) = some req at run
    obtain ⟨r,draw,done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    change eval (powers 5 r) p.val = eval (out.point ++ powers 5 r) (packed n t) at correct
    rw [← show packed out.point.length t = packed n t by rw [ok.1], packed_eval] at correct
    have same : ∀ j < 32, p.val j = row out.point t j := by
      intro j hj
      by_contra ne
      exact no ⟨⟨j,hj,ne⟩,r,draw,correct⟩
    rw [ok.2, summand, combine, combine, gates_congr same,
      leaf_congr ctx _ _ _ h.col_length same]
  · contradiction

theorem sum {len : ys.length = n} {c : OuterRound.Claim} {out : OuterRound.Result}
    (clean : Clean ctx t H (Program.lift (.sc h ys len lam) (c.program .air n)))
    (run : (Program.lift (.sc h ys len lam) (c.program .air n)).run H = some out)
    (correct : out.value = summand ctx h ys lam t out.point) :
    c.initial = mix lam (realLeaf ctx t h) +
      lam * lam * OuterRound.horner lam (residual ys t) := by
  rw [Program.lift_run, OuterRound.Claim.program_run] at run
  change c.initial = mix lam (evaluate h.state.point (V2.leaves ctx (groups n t))) + _
  rw [← summand_sum ctx h ys len lam t]
  by_contra bad
  obtain ⟨k,d,mem,m⟩ := c.miss_mark (fun _ => summand ctx h ys lam t) _
    ⟨bad,out,run,correct⟩
  apply clean (.sc h ys len lam k) d _ m
  rw [Program.lift_trace]
  exact List.mem_map.mpr ⟨(k,d),mem,rfl⟩

theorem chain {c : Cursor}
    (clean : Clean ctx t H (Program.chain ctx h p c))
    (run : (Program.chain ctx h p c).run H = some req)
    (correct : req.value = eval req.point (packed n t)) :
    h.state.node = realLeaf ctx t h ∧ ¬Live n t c.past := by
  unfold Program.chain at clean run
  split at run
  · next len =>
    rw [dite_eq_left len] at clean
    obtain ⟨⟨d,r⟩,draw,hd,rest,hr⟩ := clean.next run
    obtain ⟨out,replay,hc,hb,hbr⟩ := rest.next hr
    have eq := hc.sum replay (hb.batch hbr correct)
    obtain ⟨ok,no,_⟩ := hd.draw draw
    constructor
    · by_contra ne
      exact no len ⟨Or.inl (Ne.symm ne),r,ok,eq.symm⟩
    · exact fun live => no len ⟨Or.inr live,r,ok,eq.symm⟩
  · contradiction

theorem after {s : OuterGkr.State}
    (clean : Clean ctx t H (Program.after n ctx p s))
    (run : (Program.after n ctx p s).run H = some req)
    (correct : req.value = eval req.point (packed n t)) :
    GatesOK n t ∧ s.node = evaluate s.point (tree n ctx t) := by
  unfold Program.after at clean run
  split at run
  · next size =>
    rw [dite_eq_left size] at clean
    obtain ⟨c,weights,hw,hc,hcr⟩ := clean.next run
    have ⟨leaf,dead⟩ := hc.chain hcr correct
    exact ⟨gates_ok (hw.weights (Nat.zero_add _) weights dead),leaf⟩
  · contradiction

theorem boundary {s : OuterGkr.State}
    (clean : Clean ctx t H (Program.lift Key.tree (V2.program ctx (n+5) p.tree)))
    (run : (Program.lift Key.tree (V2.program ctx (n+5) p.tree)).run H = some s)
    (leaf : s.node = evaluate s.point (tree n ctx t)) :
    V2.LogUpOK ctx (n+5) (groups n t) p.tree := by
  rw [Program.lift_run, V2.program_run] at run
  have no : V2.Clean (fun _ => tree n ctx t) (fun k => H (.tree k))
      (V2.program ctx (n+5) p.tree) := by
    intro k d hd
    apply clean (.tree k) d
    rw [Program.lift_trace]
    exact List.mem_map.mpr ⟨(k,d),hd,rfl⟩
  obtain ⟨den,he,hb⟩ := V2.recover_boundary no run leaf
  exact ⟨den,(Ext.read_iff ..).mpr he,(V2.logup_iff ..).mpr ⟨groups_size _ _,hb⟩⟩

end Clean

theorem recover {ctx : Context} {cm : Commitment} {t : Trace} {H : Oracle n}
    {b : ByteArray} {req : Request}
    (clean : Clean (bindTrace n ctx cm) t H (program n ctx cm b))
    (run : requestWith H ctx cm b = some req)
    (correct : req.value = eval req.point (packed n t)) :
    Valid n ctx cm t b := by
  rw [← program_run] at run
  unfold program at run clean
  cases hp : parse? n b with
  | none => rw [hp] at run; contradiction
  | some p =>
    rw [hp] at run clean
    obtain ⟨s,treeRun,ht,ha,airRun⟩ := clean.next run
    obtain ⟨gates,leaf⟩ := ha.after airRun correct
    exact ⟨gates,p,hp,ht.boundary treeRun leaf⟩

end Cryptix.CertiAkita.OuterAir
