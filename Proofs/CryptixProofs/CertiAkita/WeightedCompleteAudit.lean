import CryptixProofs.CertiAkita.WeightedPaired

/-!
# Locks for the weighted M22 opening and the paired component sum

The full opening bound has no continuation event. Matrix binding
and any mismatch of public inputs appear in the combined theorem.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Complete.sourceMark : Source.Reader → Test :=
fun f D k y =>
  (Query.joint (f D) D k y ∨ Later.mark (Source.seed f) D k y) ∨ Terminal.mark (Entry.terminal (Source.seed f)) D k y
-/
#guard_msgs (whitespace := lax) in
#print Complete.sourceMark

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Complete.mark : Scope → Test :=
fun scope => Complete.sourceMark fun x => scope
-/
#guard_msgs (whitespace := lax) in
#print Complete.mark

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Complete.ScopedForgery.{u_1} : {W : Type u_1} →
  Scope → (Adv W → Input) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} scope input Nv st =>
  have b := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  Forgery input Nv st ∧ Aligned scope st.2 b.point b.targets b.em
-/
#guard_msgs (whitespace := lax) in
#print Complete.ScopedForgery

/--
info: @Complete.early_later : ∀ {scope : Scope} {D : Table} {k : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {y z : Cryptix.CertiWHIR.Qrom.WhirQromY} {seed : Entry.Seed}, Query.joint scope D k y → Later.mark seed D k z → False
-/
#guard_msgs (whitespace := lax) in
#check @Complete.early_later

/--
info: @Complete.before_terminal : ∀ {scope : Scope} {D : Table} {k : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {y z : Cryptix.CertiWHIR.Qrom.WhirQromY} {seed : Entry.Seed} {start : Terminal.Seed},
  Query.joint scope D k y ∨ Later.mark seed D k y → Terminal.mark start D k z → False
-/
#guard_msgs (whitespace := lax) in
#check @Complete.before_terminal

/--
info: @Complete.stable : ∀ {f : Source.Reader}, Source.Steady f → Stable (Complete.sourceMark f)
-/
#guard_msgs (whitespace := lax) in
#check @Complete.stable

/--
info: Complete.rate : ∀ (f : Source.Reader) (D : Table) (k : Cryptix.CertiWHIR.Qrom.WhirQromX),
  Cryptix.CertiFRI.Oracle.FractionLE (Complete.sourceMark f D k) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @Complete.rate

/--
info: @Complete.clean_parts : ∀ {D : Table} {f : Source.Reader},
  ¬Trouble (Complete.sourceMark f) D →
    ¬Trouble (Query.joint (f D)) D ∧
      ¬Later.Hit (Source.seed f) D ∧ ¬∃ k y, D k = some y ∧ Terminal.mark (Entry.terminal (Source.seed f)) D k y
-/
#guard_msgs (whitespace := lax) in
#check @Complete.clean_parts

/--
info: @Complete.suffix : ∀ {D : Table} {f : Source.Reader}, ¬Trouble (Complete.sourceMark f) D → Query.Suffix (f D) D
-/
#guard_msgs (whitespace := lax) in
#check @Complete.suffix

/--
info: @Complete.from_source : ∀ {D : Table} {f : Source.Reader} {i : Input} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF}
  {H : Answers},
  ¬Trouble (Complete.sourceMark f) D →
    Aligned (f D) D i.point i.targets i.em →
      Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
            Cryptix.CertiAkita.BlindedHop.cert.params i.point i.targets (some i.em) i.proof =
          some (root, mask) →
        Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (recorder i.point i.targets i.em i.proof) → ValidOpening D i root mask
-/
#guard_msgs (whitespace := lax) in
#check @Complete.from_source

/--
info: @Complete.of_accept : ∀ {D : Table} {scope : Scope} {i : Input} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF}
  {H : Answers},
  ¬Trouble (Complete.mark scope) D →
    Aligned scope D i.point i.targets i.em →
      Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
            Cryptix.CertiAkita.BlindedHop.cert.params i.point i.targets (some i.em) i.proof =
          some (root, mask) →
        Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (recorder i.point i.targets i.em i.proof) → ValidOpening D i root mask
-/
#guard_msgs (whitespace := lax) in
#check @Complete.of_accept

/--
info: @Complete.detected : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) (Nv : ℕ) (st : Outcome W Nv),
  Complete.ScopedForgery scope input Nv st → Trouble (Complete.mark scope) st.2 ∨ Missing (programOf input) Nv st
-/
#guard_msgs (whitespace := lax) in
#check @Complete.detected

/--
info: @Complete.split_scope : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) (Nv : ℕ) (st : Outcome W Nv),
  Forgery input Nv st → ScopeError scope input Nv st ∨ Complete.ScopedForgery scope input Nv st
-/
#guard_msgs (whitespace := lax) in
#check @Complete.split_scope

/--
info: @Complete.mark_bound : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) {f : Source.Reader},
  Source.Steady f →
    Q + Nv ≤ 2 ^ 128 →
      Cryptix.CertiFRI.Qrom.measProb (fun st => Trouble (Complete.sourceMark f) st.2)
          (experiment (programOf input) hAdvU hψ Q Nv) ≤
        49 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Complete.mark_bound

/--
info: @Complete.source_bound : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) {f : Source.Reader},
  Source.Steady f →
    ∀ {E : Outcome W Nv → Prop} [inst_1 : DecidablePred E],
      (∀ (st : Outcome W Nv), E st → Trouble (Complete.sourceMark f) st.2 ∨ Missing (programOf input) Nv st) →
        Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
          Q + Nv ≤ 2 ^ 128 →
            Cryptix.CertiFRI.Qrom.measProb E (experiment (programOf input) hAdvU hψ Q Nv) ≤
              50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Complete.source_bound

/--
info: @Complete.scoped_bound : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    Q + Nv ≤ 2 ^ 128 →
      Cryptix.CertiFRI.Qrom.measProb (Complete.ScopedForgery scope input Nv)
          (experiment (programOf input) hAdvU hψ Q Nv) ≤
        50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Complete.scoped_bound

/--
info: @Complete.adaptive_bound : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    Q + Nv ≤ 2 ^ 128 →
      have run := experiment (programOf input) hAdvU hψ Q Nv;
      Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) run ≤
        Cryptix.CertiFRI.Qrom.measProb (ScopeError scope input Nv) run + 50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Complete.adaptive_bound

/--
info: @Complete.fixed_bound : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) (p : Parameters),
  (∀ (a : Adv W), p = { point := (input a).point, targets := (input a).targets, weights := (input a).em.msbWeights }) →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      Q + Nv ≤ 2 ^ 128 →
        Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
          50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Complete.fixed_bound

/--
info: @Complete.fixed_at_64 : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) (p : Parameters),
  (∀ (a : Adv W), p = { point := (input a).point, targets := (input a).targets, weights := (input a).em.msbWeights }) →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      Q + Nv ≤ 2 ^ 64 →
        Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
          50 / 64 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Complete.fixed_at_64

/--
info: @Complete.at_most_128 : ∀ {N : ℕ}, N ≤ 2 ^ 64 → cap N ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Complete.at_most_128

/--
info: @Complete.paired_and_weighted : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) {T : Type} [inst_1 : Fintype T] (packet : T → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Pinned.Domain Cryptix.CertiBlake2b.Digest64 T)
  (q : ℕ) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      ∀ {N : ℕ},
        q + 101 ≤ N →
          Q + Nv ≤ N →
            N ≤ 2 ^ 64 →
              have run := experiment (programOf input) hAdvU hψ Q Nv;
              Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor q
                      (Cryptix.CertiAkita.OuterAir.Paired.Pinned.bad packet s) +
                    Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) run +
                  35 / 256 * cap N ≤
                Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor q
                      (Cryptix.CertiAkita.OuterAir.Paired.Pinned.binding packet s) +
                    Cryptix.CertiFRI.Qrom.measProb (ScopeError scope input Nv) run +
                  cap N
-/
#guard_msgs (whitespace := lax) in
#check @Complete.paired_and_weighted

/--
info: @Complete.paired_fixed : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) {T : Type} [inst_1 : Fintype T] (packet : T → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Pinned.Domain Cryptix.CertiBlake2b.Digest64 T)
  (q : ℕ) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      ∀ {N : ℕ},
        q + 101 ≤ N →
          Q + Nv ≤ N →
            N ≤ 2 ^ 64 →
              ∀ (p : Parameters),
                (∀ (a : Adv W),
                    p =
                      { point := (input a).point, targets := (input a).targets, weights := (input a).em.msbWeights }) →
                  have run := experiment (programOf input) hAdvU hψ Q Nv;
                  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor q
                          (Cryptix.CertiAkita.OuterAir.Paired.Pinned.bad packet s) +
                        Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) run +
                      35 / 256 * cap N ≤
                    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor q
                        (Cryptix.CertiAkita.OuterAir.Paired.Pinned.binding packet s) +
                      cap N
-/
#guard_msgs (whitespace := lax) in
#check @Complete.paired_fixed

/--
info: @Complete.paired_conditional : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) {T : Type} [inst_1 : Fintype T] (packet : T → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Pinned.Domain Cryptix.CertiBlake2b.Digest64 T)
  (q : ℕ) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      ∀ {N : ℕ},
        q + 101 ≤ N →
          Q + Nv ≤ N →
            N ≤ 2 ^ 64 →
              Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor q
                      (Cryptix.CertiAkita.OuterAir.Paired.Pinned.binding packet s) +
                    Cryptix.CertiFRI.Qrom.measProb (ScopeError scope input Nv)
                      (experiment (programOf input) hAdvU hψ Q Nv) ≤
                  35 / 256 * cap N →
                have run := experiment (programOf input) hAdvU hψ Q Nv;
                Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor q
                        (Cryptix.CertiAkita.OuterAir.Paired.Pinned.bad packet s) +
                      Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) run ≤
                    cap N ∧
                  cap N ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Complete.paired_conditional

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.early_later' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.early_later

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.before_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.before_terminal

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.clean_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.clean_parts

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.suffix

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.from_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.from_source

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.of_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.of_accept

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.detected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.detected

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.split_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.split_scope

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.mark_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.mark_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.source_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.source_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.scoped_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.scoped_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.adaptive_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.adaptive_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.fixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.fixed_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.fixed_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.fixed_at_64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.at_most_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.at_most_128

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.paired_and_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.paired_and_weighted

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.paired_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.paired_fixed

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Complete.paired_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Complete.paired_conditional
