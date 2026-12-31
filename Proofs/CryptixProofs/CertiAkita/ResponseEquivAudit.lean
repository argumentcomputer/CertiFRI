import CryptixProofs.CertiAkita.ResponseEquivDigest

/-!
# Quantum answer relabeling and digest equivalence locks

These checks cover the relabeled prover, conjugated oracle and
probability of each final event. The XOR instance uses the actual
eight-word representations of both digest types.
-/

open Cryptix.CertiAkita.Qrom Cryptix.CertiFRI.Qrom

/--
info: def Cryptix.CertiAkita.Qrom.ResponseEquiv.operation : {U V : Type} → U ≃ V → (U → Equiv.Perm U) → V → Equiv.Perm V :=
fun {U V} e op v => e.symm.trans (Equiv.trans (op (e.symm v)) e)
-/
#guard_msgs (whitespace := lax) in
#print ResponseEquiv.operation

/--
info: def Cryptix.CertiAkita.Qrom.ResponseEquiv.layout : {X U V W : Type} → U ≃ V → X × U × W ≃ X × V × W :=
fun {X U V W} e => (Equiv.refl X).prodCongr (e.prodCongr (Equiv.refl W))
-/
#guard_msgs (whitespace := lax) in
#print ResponseEquiv.layout

/--
info: def Cryptix.CertiAkita.Qrom.ResponseEquiv.embed : {X U V W : Type} → U ≃ V → QState (X × U × W) → QState (X × V × W) :=
fun {X U V W} e ψ s => ψ ((ResponseEquiv.layout e).symm s)
-/
#guard_msgs (whitespace := lax) in
#print ResponseEquiv.embed

/--
info: def Cryptix.CertiAkita.Qrom.ResponseEquiv.liftStep : {X U V W : Type} →
  U ≃ V → (QState (X × U × W) → QState (X × U × W)) → QState (X × V × W) → QState (X × V × W) :=
fun {X U V W} e F ψ => ResponseEquiv.embed e (F (ResponseEquiv.embed e.symm ψ))
-/
#guard_msgs (whitespace := lax) in
#print ResponseEquiv.liftStep

/--
info: def Cryptix.CertiAkita.Qrom.ResponseEquiv.simulator : {X U V W : Type} →
  U ≃ V →
    [inst : Fintype X] →
      [inst_1 : Fintype U] → [inst_2 : Fintype V] → [inst_3 : Fintype W] → Prover X U W → Prover X V W :=
fun {X U V W} e [Fintype X] [Fintype U] [Fintype V] [Fintype W] A =>
  { init := ResponseEquiv.embed e A.init, norm := ⋯, step := fun j => ResponseEquiv.liftStep e (A.step j),
    unitary := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print ResponseEquiv.simulator

/--
info: def Cryptix.CertiAkita.Qrom.ResponseEquiv.digest : Cryptix.CertiBlake2b.Digest64 ≃ Cryptix.CertiFRI.P3.Digest64 :=
{ toFun := Cryptix.CertiBlake2b.P3Bridge.toP3Digest, invFun := Cryptix.CertiBlake2b.P3Bridge.ofP3Digest,
  left_inv := Cryptix.CertiBlake2b.P3Bridge.ofP3Digest_toP3Digest,
  right_inv := Cryptix.CertiBlake2b.P3Bridge.toP3Digest_ofP3Digest }
-/
#guard_msgs (whitespace := lax) in
#print ResponseEquiv.digest

/--
info: def Cryptix.CertiAkita.Qrom.ResponseEquiv.p3Xor : Cryptix.CertiFRI.P3.Digest64 →
  Equiv.Perm Cryptix.CertiFRI.P3.Digest64 :=
ResponseEquiv.operation ResponseEquiv.digest Cryptix.CertiAkita.Qrom.xor
-/
#guard_msgs (whitespace := lax) in
#print ResponseEquiv.p3Xor

/--
info: @ResponseEquiv.operation_blank : ∀ {U V : Type} (e : U ≃ V) (op : U → Equiv.Perm U) (u₀ : U),
  (∀ (u : U), (op u) u₀ = u) → ∀ (v : V), (ResponseEquiv.operation e op v) (e u₀) = v
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.operation_blank

/--
info: @ResponseEquiv.unembed : ∀ {X U V W : Type} (e : U ≃ V) (ψ : QState (X × U × W)),
  ResponseEquiv.embed e.symm (ResponseEquiv.embed e ψ) = ψ
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.unembed

/--
info: @ResponseEquiv.lift_embed : ∀ {X U V W : Type} (e : U ≃ V) (F : QState (X × U × W) → QState (X × U × W))
  (ψ : QState (X × U × W)), ResponseEquiv.liftStep e F (ResponseEquiv.embed e ψ) = ResponseEquiv.embed e (F ψ)
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.lift_embed

/--
info: @ResponseEquiv.call : ∀ {X U V W : Type} (e : U ≃ V) (op : U → Equiv.Perm U) (H : X → U) (ψ : QState (X × U × W)),
  permUnitary (stdOraclePerm (ResponseEquiv.operation e op) (⇑e ∘ H)) (ResponseEquiv.embed e ψ) =
    ResponseEquiv.embed e (permUnitary (stdOraclePerm op H) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.call

/--
info: @ResponseEquiv.embed_norm : ∀ {X U V W : Type} (e : U ≃ V) [inst : Fintype X] [inst_1 : Fintype U] [inst_2 : Fintype V]
  [inst_3 : Fintype W] (ψ : QState (X × U × W)), sqNorm (ResponseEquiv.embed e ψ) = sqNorm ψ
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.embed_norm

/--
info: @ResponseEquiv.lift_unitary : ∀ {X U V W : Type} (e : U ≃ V) [inst : Fintype X] [inst_1 : Fintype U]
  [inst_2 : Fintype V] [inst_3 : Fintype W] {F : QState (X × U × W) → QState (X × U × W)},
  IsUnitary F → IsUnitary (ResponseEquiv.liftStep e F)
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.lift_unitary

/--
info: @ResponseEquiv.measure_embed : ∀ {X U V W : Type} (e : U ≃ V) [inst : Fintype X] [inst_1 : Fintype U]
  [inst_2 : Fintype V] [inst_3 : Fintype W] (ψ : QState (X × U × W)) (P : W → Prop),
  measProb (fun v => P v.2.2) (ResponseEquiv.embed e ψ) = measProb (fun v => P v.2.2) ψ
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.measure_embed

/--
info: @ResponseEquiv.run_simulator : ∀ {X U V W : Type} (e : U ≃ V) [inst : Fintype X] [inst_1 : Fintype U]
  [inst_2 : Fintype V] [inst_3 : Fintype W] (A : Prover X U W) (op : U → Equiv.Perm U) (H : X → U) (Q : ℕ),
  runWithOracle (⇑e ∘ H) (ResponseEquiv.simulator e A).step (permOracleV (ResponseEquiv.operation e op))
      (ResponseEquiv.simulator e A).init Q =
    ResponseEquiv.embed e (runWithOracle H A.step (permOracleV op) A.init Q)
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.run_simulator

/--
info: @ResponseEquiv.readout_eq : ∀ {X U V W : Type} (e : U ≃ V) [inst : Fintype X] [inst_1 : Fintype U] [inst_2 : Fintype V]
  [inst_3 : Fintype W] (A : Prover X U W) (op : U → Equiv.Perm U) (H : X → U) (Q : ℕ) (P : W → Prop),
  measProb (fun v => P v.2.2)
      ((ResponseEquiv.simulator e A).step Q
        (runWithOracle (⇑e ∘ H) (ResponseEquiv.simulator e A).step (permOracleV (ResponseEquiv.operation e op))
          (ResponseEquiv.simulator e A).init Q)) =
    measProb (fun a => P a.2.2) (A.step Q (runWithOracle H A.step (permOracleV op) A.init Q))
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.readout_eq

/--
info: @ResponseEquiv.probability_eq : ∀ {X U V W : Type} (e : U ≃ V) [inst : Fintype X] [inst_1 : Fintype U]
  [inst_2 : Fintype V] [inst_3 : Fintype W] (A : Prover X U W) (op : U → Equiv.Perm U) [inst_4 : DecidableEq X] (Q : ℕ)
  (P : W → (X → V) → Prop),
  (probability A op Q fun w H => P w (⇑e ∘ H)) =
    probability (ResponseEquiv.simulator e A) (ResponseEquiv.operation e op) Q P
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.probability_eq

/--
info: ResponseEquiv.digest_bytes : ∀ (u : Cryptix.CertiBlake2b.Digest64), (ResponseEquiv.digest u).toBytes = u.toBytes
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.digest_bytes

/--
info: ResponseEquiv.digest_zero : ResponseEquiv.digest Cryptix.CertiBlake2b.Digest64.zero =
  Cryptix.CertiFRI.P3.V7.V7Challenger.zeroDigest
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.digest_zero

/--
info: ResponseEquiv.p3_apply : ∀ (u v : Cryptix.CertiFRI.P3.Digest64),
  (ResponseEquiv.p3Xor u) v =
    { w0 := u.w0 ^^^ v.w0, w1 := u.w1 ^^^ v.w1, w2 := u.w2 ^^^ v.w2, w3 := u.w3 ^^^ v.w3, w4 := u.w4 ^^^ v.w4,
      w5 := u.w5 ^^^ v.w5, w6 := u.w6 ^^^ v.w6, w7 := u.w7 ^^^ v.w7 }
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.p3_apply

/--
info: ResponseEquiv.p3_blank : ∀ (u : Cryptix.CertiFRI.P3.Digest64),
  (ResponseEquiv.p3Xor u) (ResponseEquiv.digest Cryptix.CertiBlake2b.Digest64.zero) = u
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.p3_blank

/--
info: ResponseEquiv.v7_blank : ∀ (u : Cryptix.CertiFRI.P3.Digest64),
  (ResponseEquiv.p3Xor u) Cryptix.CertiFRI.P3.V7.V7Challenger.zeroDigest = u
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.v7_blank

/--
info: @ResponseEquiv.digest_eq : ∀ {X W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype W]
  (A : Prover X Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (P : W → (X → Cryptix.CertiFRI.P3.Digest64) → Prop),
  (probability A Cryptix.CertiAkita.Qrom.xor Q fun w H => P w (Cryptix.CertiBlake2b.P3Bridge.toP3Digest ∘ H)) =
    probability (ResponseEquiv.simulator ResponseEquiv.digest A) ResponseEquiv.p3Xor Q P
-/
#guard_msgs (whitespace := lax) in
#check @ResponseEquiv.digest_eq

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.operation_blank' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.operation_blank

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.unembed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.unembed

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.lift_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.lift_embed

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.call

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.embed_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.embed_norm

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.lift_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.lift_unitary

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.measure_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.measure_embed

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.run_simulator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.run_simulator

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.readout_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.readout_eq

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.probability_eq

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.digest_bytes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.digest_bytes

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.digest_zero' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.digest_zero

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.p3_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.p3_apply

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.p3_blank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.p3_blank

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.v7_blank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.v7_blank

/--
info: 'Cryptix.CertiAkita.Qrom.ResponseEquiv.digest_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ResponseEquiv.digest_eq
