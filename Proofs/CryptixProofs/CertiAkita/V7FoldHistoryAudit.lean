import CryptixProofs.CertiAkita.V7FoldHistory

/-! Recorded fold inputs, counter readout and candidate test equality. -/

set_option pp.proofs true
open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiAkita.V7.Recovery

/--
info: def Cryptix.CertiAkita.V7.Recovery.foldSteps : (sys : System5) →
  (extra : ℕ) →
    Digest64 →
      WireHash.Table →
        (k : Fin 33) →
          PrefixChain.Side sys extra (target k) →
            Sponge.Attempt → DrawPins.Shard → Qrom.Chain.Steps (PrefixChain.Parent sys extra) :=
fun sys extra vk outside k G a π =>
  initial sys extra vk outside k G a π ++ List.map (commit sys extra π) (List.range ↑k) ++ [commit sys extra π ↑k]
-/
#guard_msgs (whitespace := lax) in
#print foldSteps

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.foldLog : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {k : Fin 33} →
            {G : PrefixChain.Side sys extra (target k)} →
              Witness sys extra b vk outside k G → List (PrefixChain.Parent sys extra) :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u => u.entry ↑k :: (u.entries ↑k ++ u.head)
-/
#guard_msgs (whitespace := lax) in
#print Witness.foldLog

/--
info: structure Cryptix.CertiAkita.V7.Recovery.Witness.FoldSame {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : WireHash.Table} {k : Fin 33} {G : PrefixChain.Side sys extra (target k)}
  (u v : Witness sys extra b vk outside k G) : Prop
number of parameters: 9
fields:
  Cryptix.CertiAkita.V7.Recovery.Witness.FoldSame.entry : ∀ i ≤ ↑k, u.entry i = v.entry i
  Cryptix.CertiAkita.V7.Recovery.Witness.FoldSame.common : u.Common v
constructor:
  Cryptix.CertiAkita.V7.Recovery.Witness.FoldSame.mk {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
    {outside : WireHash.Table} {k : Fin 33} {G : PrefixChain.Side sys extra (target k)}
    {u v : Witness sys extra b vk outside k G} (entry : ∀ i ≤ ↑k, u.entry i = v.entry i) (common : u.Common v) :
    u.FoldSame v
-/
#guard_msgs (whitespace := lax) in
#print Witness.FoldSame

/--
info: foldSteps_length : ∀ (sys : System5) (extra : ℕ) (vk : Digest64) (outside : WireHash.Table) (k : Fin 33)
  (G : PrefixChain.Side sys extra (target k)) (a : Sponge.Attempt) (π : DrawPins.Shard),
  List.length (foldSteps sys extra vk outside k G a π) = 7 + ↑k
-/
#guard_msgs (whitespace := lax) in
#check @foldSteps_length

/--
info: foldCopies : ∀ (sys : System5) (extra : ℕ) (vk : Digest64) (outside : WireHash.Table) (k : Fin 33)
  (G : PrefixChain.Side sys extra (target k)) (a : Sponge.Attempt) (π : DrawPins.Shard),
  Qrom.Chain.copied (PrefixChain.prev sys extra) (foldSteps sys extra vk outside k G a π)
-/
#guard_msgs (whitespace := lax) in
#check @foldCopies

/--
info: @Witness.fold_recorded : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} (u : Witness sys extra b vk outside k G),
  Qrom.Chain.book u.F (foldSteps sys extra vk outside k G u.a u.π) [] (G (PrefixChain.seed sys extra (target k))) =
    (u.foldLog, u.F (Sum.inl (u.entry ↑k)))
-/
#guard_msgs (whitespace := lax) in
#check @Witness.fold_recorded

/--
info: @Witness.fold_digest : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} (u : Witness sys extra b vk outside k G),
  u.digest (↑k + 1) = Cryptix.CertiBlake2b.P3Bridge.toP3Digest (u.F (Sum.inl (u.entry ↑k)))
-/
#guard_msgs (whitespace := lax) in
#check @Witness.fold_digest

/--
info: @Witness.full_betas : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} (u : Witness sys extra b vk outside k G),
  u.f.draws.betas =
    (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger u.T) 0 u.π.openingProof.commitPhaseCommits
        u.π.openingProof.commitPowWitnesses u.f.arities.length (RecoverTensor.sched u.f).2).1
-/
#guard_msgs (whitespace := lax) in
#check @Witness.full_betas

/--
info: @Witness.fold_field : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} (u : Witness sys extra b vk outside k G),
  ↑k < u.f.arities.length →
    (PrefixChain.field fun i => u.F (Sum.inr (((), u.F (Sum.inl (u.entry ↑k))), i))) =
      some ((u.f.actual (Witness.shape u)).β ↑k)
-/
#guard_msgs (whitespace := lax) in
#check @Witness.fold_field

/--
info: @Witness.fold_same : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} (u v : Witness sys extra b vk outside k G),
  u.foldLog = v.foldLog → u.FoldSame v
-/
#guard_msgs (whitespace := lax) in
#check @Witness.fold_same

/--
info: @Witness.FoldSame.sixth : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} {u v : Witness sys extra b vk outside k G},
  u.FoldSame v → u.d6 = v.d6
-/
#guard_msgs (whitespace := lax) in
#check @Witness.FoldSame.sixth

/--
info: @Witness.FoldSame.root : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} {u v : Witness sys extra b vk outside k G},
  u.FoldSame v →
    u.f.π.openingProof.commitPhaseCommits.getD (↑k) default = v.f.π.openingProof.commitPhaseCommits.getD (↑k) default
-/
#guard_msgs (whitespace := lax) in
#check @Witness.FoldSame.root

/--
info: @Witness.FoldSame.opening : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} {u v : Witness sys extra b vk outside k G},
  u.FoldSame v → (view u.f).raw 0 = (view v.f).raw 0
-/
#guard_msgs (whitespace := lax) in
#check @Witness.FoldSame.opening

/--
info: @Witness.FoldSame.commit : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} {u v : Witness sys extra b vk outside k G},
  u.FoldSame v → ↑k < u.f.arities.length → (view u.f).raw (↑k + 1) = (view v.f).raw (↑k + 1)
-/
#guard_msgs (whitespace := lax) in
#check @Witness.FoldSame.commit

/--
info: @Witness.FoldSame.tensor : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} {u v : Witness sys extra b vk outside k G},
  u.FoldSame v → u.f.draws.schedule = v.f.draws.schedule
-/
#guard_msgs (whitespace := lax) in
#check @Witness.FoldSame.tensor

/--
info: @Witness.fold_event : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {k : Fin 33} {G : PrefixChain.Side sys extra (target k)} (u v : Witness sys extra b vk outside k G)
  (policy : PrefixPrice.Interpret),
  ↑k < u.f.arities.length →
    u.foldLog = v.foldLog →
      FoldLaw.event (Profile.schedule sys) (u.f.actual (Witness.shape u))
          (PrefixPrice.rows sys extra outside policy u.a u.full) ↑k =
        FoldLaw.event (Profile.schedule sys) (v.f.actual (Witness.shape v))
          (PrefixPrice.rows sys extra outside policy v.a v.full) ↑k
-/
#guard_msgs (whitespace := lax) in
#check @Witness.fold_event

/--
info: 'Cryptix.CertiAkita.V7.Recovery.foldSteps_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms foldSteps_length

/--
info: 'Cryptix.CertiAkita.V7.Recovery.foldCopies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms foldCopies

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.fold_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.fold_recorded

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.fold_digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.fold_digest

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.full_betas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.full_betas

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.fold_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.fold_field

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.fold_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.fold_same

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.FoldSame.sixth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.FoldSame.sixth

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.FoldSame.root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.FoldSame.root

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.FoldSame.opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.FoldSame.opening

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.FoldSame.commit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.FoldSame.commit

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.FoldSame.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.FoldSame.tensor

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.fold_event' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.fold_event
