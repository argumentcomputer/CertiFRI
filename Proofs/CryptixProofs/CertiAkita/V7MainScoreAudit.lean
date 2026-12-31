import CryptixProofs.CertiAkita.V7MainScore

/-! Explicit physical PCS probability and the matrix alternative. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.WireHash.pcsScore : (sys : Cryptix.CertiAkita.V7.System5) →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiFRI.P3.Digest64 →
      {W : Type} →
        (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
          [inst : Fintype W] →
            (extra : ℕ) →
              Cryptix.CertiAkita.V7.WireHash.Table →
                ℕ →
                  Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
                      Cryptix.CertiAkita.V7.WireHash.Reply W →
                    Cryptix.CertiAkita.V7.PrefixPrice.Interpret → Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → ℝ :=
fun sys b vk {W} attempt [Fintype W] extra outside Q A policy H =>
  Cryptix.CertiAkita.Qrom.probability (Cryptix.CertiAkita.V7.WireHash.pureInner sys extra Q A H)
    Cryptix.CertiAkita.Qrom.xor Q
    (Cryptix.CertiAkita.V7.PrefixPrice.pcsOnly sys extra b vk outside policy
      (attempt ∘ Cryptix.CertiAkita.Qrom.Local.output))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.pcsScore

/--
info: Cryptix.CertiAkita.V7.WireHash.compare : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64) {W : Type}
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W] (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (Q : ℕ)
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
      Cryptix.CertiAkita.V7.WireHash.Reply W)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap sys b ≤ Cryptix.CertiAkita.V7.WireHash.span sys extra →
          ∀ (h : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
            Cryptix.CertiAkita.V7.WireHash.innerScore sys b vk attempt extra outside Q A h ≤
              Cryptix.CertiAkita.V7.MainPrice.total sys b Q +
                  Cryptix.CertiAkita.V7.WireHash.pcsScore sys b vk attempt extra outside Q A policy h +
                1 / 2 ^ 1402
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.compare

/--
info: Cryptix.CertiAkita.V7.WireHash.isolate_pcs : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) {W : Type} (packet : W → ByteArray)
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W] (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (Q : ℕ)
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
      Cryptix.CertiAkita.V7.WireHash.Reply W)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap sys b ≤ Cryptix.CertiAkita.V7.WireHash.span sys extra →
          Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
            ∃ h,
              Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                  (Cryptix.CertiAkita.V7.WireHash.attemptBad sys b vk permit s ctx packet attempt extra outside) ≤
                (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
                      Cryptix.CertiAkita.OuterAir.Paired.Public.found s ctx table packet w (H ∘ Sum.inl)) +
                    21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q +
                  (Cryptix.CertiAkita.V7.MainPrice.total sys b Q +
                      Cryptix.CertiAkita.V7.WireHash.pcsScore sys b vk attempt extra outside Q A policy h +
                    1 / 2 ^ 1402)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.isolate_pcs

/--
info: 'Cryptix.CertiAkita.V7.WireHash.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.compare

/--
info: 'Cryptix.CertiAkita.V7.WireHash.isolate_pcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.isolate_pcs
