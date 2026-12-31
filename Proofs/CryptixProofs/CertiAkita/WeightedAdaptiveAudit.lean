import CryptixProofs.CertiAkita.WeightedAirBound

/-!
# Locks for adaptive public arrays and corresponding envelopes

Only a mismatch of the high-half weight rule remains in the
weighted opening reduction. The request must match the one
supplied to the quantum verifier experiment.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.Matches : Adaptive.Policy → Input → Prop :=
fun policy i => policy i.point i.targets = i.em.msbWeights
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.Matches

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.Covered.{u_1} : {W : Type u_1} →
  Adaptive.Policy → (Adv W → Input) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} policy input Nv st =>
  Forgery input Nv st ∧ Adaptive.Matches policy (input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1))
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.Covered

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.Mismatch.{u_1} : {W : Type u_1} →
  Adaptive.Policy → (Adv W → Input) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} policy input Nv st =>
  have i := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  ∃ root mask,
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 st.2)
          Cryptix.CertiAkita.BlindedHop.cert.params i.point i.targets (some i.em) i.proof =
        some (root, mask) ∧
      ¬Adaptive.Matches policy i
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.Mismatch

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.EnvelopeFailure.{u_1} : {W : Type u_1} →
  (Adv W → Input) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} input Nv st => AirEvent.Bad st.2 (input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1))
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.EnvelopeFailure

/--
info: Adaptive.of_accept : ∀ (policy : Adaptive.Policy) {D : Table} {i : Input} {H : Answers}
  {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF},
  ¬Trouble (Complete.sourceMark (Adaptive.scope policy)) D →
    Adaptive.Matches policy i →
      Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
            Cryptix.CertiAkita.BlindedHop.cert.params i.point i.targets (some i.em) i.proof =
          some (root, mask) →
        Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (recorder i.point i.targets i.em i.proof) → ValidOpening D i root mask
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.of_accept

/--
info: @Adaptive.detected : ∀ {W : Type u_1} (policy : Adaptive.Policy) (input : Adv W → Input) (Nv : ℕ) (st : Outcome W Nv),
  Adaptive.Covered policy input Nv st →
    Trouble (Complete.sourceMark (Adaptive.scope policy)) st.2 ∨ Missing (programOf input) Nv st
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.detected

/--
info: @Adaptive.classify : ∀ {W : Type u_1} (policy : Adaptive.Policy) (input : Adv W → Input) (Nv : ℕ) (st : Outcome W Nv),
  Forgery input Nv st → Adaptive.Mismatch policy input Nv st ∨ Adaptive.Covered policy input Nv st
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.classify

/--
info: @Adaptive.covered_bound : ∀ {W : Type u_1} (policy : Adaptive.Policy) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    Q + Nv ≤ 2 ^ 128 →
      Cryptix.CertiFRI.Qrom.measProb (Adaptive.Covered policy input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
        50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.covered_bound

/--
info: @Adaptive.reduction : ∀ {W : Type u_1} (policy : Adaptive.Policy) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    Q + Nv ≤ 2 ^ 128 →
      have run := experiment (programOf input) hAdvU hψ Q Nv;
      Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) run ≤
        Cryptix.CertiFRI.Qrom.measProb (Adaptive.Mismatch policy input Nv) run + 50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.reduction

/--
info: @Adaptive.opening_bound : ∀ {W : Type u_1} (policy : Adaptive.Policy) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  (∀ (a : Adv W), Adaptive.Matches policy (input a)) →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      Q + Nv ≤ 2 ^ 128 →
        Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
          50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.opening_bound

/--
info: @Adaptive.opening_at_64 : ∀ {W : Type u_1} (policy : Adaptive.Policy) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  (∀ (a : Adv W), Adaptive.Matches policy (input a)) →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      Q + Nv ≤ 2 ^ 64 →
        Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
          50 / 64 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.opening_at_64

/--
info: @Adaptive.failure_implies : ∀ {W : Type u_1} (input : Adv W → Input) (Nv : ℕ) (st : Outcome W Nv),
  Adaptive.EnvelopeFailure input Nv st → Forgery input Nv st
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.failure_implies

/--
info: @Adaptive.envelope_reduction : ∀ {W : Type u_1} (policy : Adaptive.Policy) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    Q + Nv ≤ 2 ^ 128 →
      have run := experiment (programOf input) hAdvU hψ Q Nv;
      Cryptix.CertiFRI.Qrom.measProb (Adaptive.EnvelopeFailure input Nv) run ≤
        Cryptix.CertiFRI.Qrom.measProb (Adaptive.Mismatch policy input Nv) run + 50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.envelope_reduction

/--
info: @Adaptive.envelope_at_64 : ∀ {W : Type u_1} (policy : Adaptive.Policy) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  (∀ (a : Adv W), Adaptive.Matches policy (input a)) →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      Q + Nv ≤ 2 ^ 64 →
        Cryptix.CertiFRI.Qrom.measProb (Adaptive.EnvelopeFailure input Nv)
            (experiment (programOf input) hAdvU hψ Q Nv) ≤
          50 / 64 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.envelope_at_64

/--
info: @Adaptive.paired_reduction : ∀ {W : Type u_1} (policy : Adaptive.Policy) (input : Adv W → Input) [inst : Fintype W]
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
                    Cryptix.CertiFRI.Qrom.measProb (Adaptive.Mismatch policy input Nv) run +
                  cap N
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.paired_reduction

/--
info: @Adaptive.paired_conditional : ∀ {W : Type u_1} (policy : Adaptive.Policy) (input : Adv W → Input) [inst : Fintype W]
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
                    Cryptix.CertiFRI.Qrom.measProb (Adaptive.Mismatch policy input Nv)
                      (experiment (programOf input) hAdvU hψ Q Nv) ≤
                  35 / 256 * cap N →
                have run := experiment (programOf input) hAdvU hψ Q Nv;
                Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor q
                        (Cryptix.CertiAkita.OuterAir.Paired.Pinned.bad packet s) +
                      Cryptix.CertiFRI.Qrom.measProb (Adaptive.EnvelopeFailure input Nv) run ≤
                    cap N ∧
                  cap N ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.paired_conditional

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.of_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.of_accept

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.detected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.detected

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.classify

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.covered_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.covered_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.reduction

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.opening_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.opening_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.opening_at_64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.opening_at_64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.failure_implies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.failure_implies

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.envelope_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.envelope_reduction

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.envelope_at_64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.envelope_at_64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.paired_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.paired_reduction

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.paired_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.paired_conditional
