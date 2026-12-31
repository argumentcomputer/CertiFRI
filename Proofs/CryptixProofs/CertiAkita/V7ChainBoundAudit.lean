import CryptixProofs.CertiAkita.V7ChainBound

/-!
# Physical query bounds for β and γ

These signatures retain the original scalar prover and its adaptively
selected attempt for each estimate.
-/

open Cryptix.CertiAkita.V7

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.input : {W : Type} → (W → Option Sponge.Attempt) → W → Sponge.Attempt :=
fun {W} attempt w => (attempt w).getD Checked.empty
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.input

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.incident₂ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        WireHash.Table →
          {W : Type} →
            (W → Option Sponge.Attempt) →
              (PrefixChain.Side sys extra 2 → PrefixChain.Context → Cryptix.CertiFRI.P3.Fp5Model → Prop) →
                W → PinDraw.World sys extra → Prop :=
fun sys extra b vk outside {W} attempt P w T =>
  ∃ a,
    attempt w = some a ∧
      PrefixChain.Ready sys extra b vk outside a T ∧
        P (Cryptix.CertiAkita.Qrom.Restriction.outside (PrefixChain.embed sys extra 2) T)
          (PrefixChain.data sys extra vk outside a T) (PrefixChain.beta sys extra vk outside a T)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.incident₂

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.incident₃ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        WireHash.Table →
          {W : Type} →
            (W → Option Sponge.Attempt) →
              (PrefixChain.Side sys extra 3 →
                  PrefixChain.Context × Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop) →
                W → PinDraw.World sys extra → Prop :=
fun sys extra b vk outside {W} attempt P w T =>
  ∃ a,
    attempt w = some a ∧
      PrefixChain.Ready sys extra b vk outside a T ∧
        P (Cryptix.CertiAkita.Qrom.Restriction.outside (PrefixChain.embed sys extra 3) T)
          (PrefixChain.data sys extra vk outside a T, PrefixChain.beta sys extra vk outside a T)
          (PrefixChain.gamma sys extra vk outside a T)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.incident₃

/--
info: PrefixChain.second_bound : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table) {W : Type} (attempt : W → Option Sponge.Attempt)
  [inst : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover (WireHash.Right sys extra) WireHash.Reply W) (Q : ℕ),
  FixedKey.check (Profile.capped sys) b = true →
    ∀ {ε : ℝ},
      0 ≤ ε →
        ∀ (P : PrefixChain.Side sys extra 2 → PrefixChain.Context → Cryptix.CertiFRI.P3.Fp5Model → Prop),
          (∀ (G : PrefixChain.Side sys extra 2) (c : PrefixChain.Context),
              Cryptix.CertiFRI.Oracle.FractionLE (P G c) ε) →
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                (PrefixChain.incident₂ sys extra b vk outside attempt P) ≤
              Cryptix.CertiAkita.Qrom.Chain.price Q 3 ε
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.second_bound

/--
info: PrefixChain.third_bound : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table) {W : Type} (attempt : W → Option Sponge.Attempt)
  [inst : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover (WireHash.Right sys extra) WireHash.Reply W) (Q : ℕ),
  FixedKey.check (Profile.capped sys) b = true →
    ∀ {ε : ℝ},
      0 ≤ ε →
        ∀
          (P :
            PrefixChain.Side sys extra 3 →
              PrefixChain.Context × Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop),
          (∀ (G : PrefixChain.Side sys extra 3) (c : PrefixChain.Context × Cryptix.CertiFRI.P3.Fp5Model),
              Cryptix.CertiFRI.Oracle.FractionLE (P G c) ε) →
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                (PrefixChain.incident₃ sys extra b vk outside attempt P) ≤
              Cryptix.CertiAkita.Qrom.Chain.price Q 4 ε
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.third_bound

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.second_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.second_bound

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.third_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.third_bound
