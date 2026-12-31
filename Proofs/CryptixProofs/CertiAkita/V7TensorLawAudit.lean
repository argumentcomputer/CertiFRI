import CryptixProofs.CertiAkita.V7TensorLaw

/-! Tensor event bound under the physical geometry. -/

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.V7.TensorLaw.Geometry (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (s : Cryptix.CertiAkita.V7.Schedule) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.V7.TensorLaw.Geometry.height : u.P.n ≤ s.height
  Cryptix.CertiAkita.V7.TensorLaw.Geometry.blowup : u.P.n = u.P.arities.sum + (8 + s.lb)
  Cryptix.CertiAkita.V7.TensorLaw.Geometry.degree : u.P.finalDegree = 2 ^ 8
  Cryptix.CertiAkita.V7.TensorLaw.Geometry.width : Cryptix.CertiFRI.Fri.tensorNumChallenges u.W +
        Cryptix.CertiFRI.Fri.tensorNumChallenges u.M ≤
      32
  Cryptix.CertiAkita.V7.TensorLaw.Geometry.inj : ∀ (j : ℕ), Function.Injective (u.coord j)
constructor:
  Cryptix.CertiAkita.V7.TensorLaw.Geometry.mk {u : Cryptix.CertiAkita.V7.PcsStep.Run}
    {s : Cryptix.CertiAkita.V7.Schedule} (height : u.P.n ≤ s.height) (blowup : u.P.n = u.P.arities.sum + (8 + s.lb))
    (degree : u.P.finalDegree = 2 ^ 8)
    (width : Cryptix.CertiFRI.Fri.tensorNumChallenges u.W + Cryptix.CertiFRI.Fri.tensorNumChallenges u.M ≤ 32)
    (inj : ∀ (j : ℕ), Function.Injective (u.coord j)) : Cryptix.CertiAkita.V7.TensorLaw.Geometry u s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorLaw.Geometry

/--
info: def Cryptix.CertiAkita.V7.TensorLaw.event : Cryptix.CertiAkita.V7.Schedule →
  (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
    Cryptix.CertiAkita.V7.DrawPins.Rows →
      Cryptix.CertiFRI.PcsRbr.TensorChal Cryptix.CertiFRI.P3.Fp5Model u.W u.M → Prop :=
fun s u com r =>
  u.BadClaims com s.physicalTheta ∧
    { P := u.P, W := u.W, M := u.M, coord := u.coord, pf := u.pf, msg := u.msg, r := r, β := u.β,
          idx := u.idx }.TensorMiss
      com s.physicalTheta
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorLaw.event

/--
info: def Cryptix.CertiAkita.V7.TensorLaw.batch : Cryptix.CertiAkita.V7.Schedule → Cryptix.CertiAkita.V7.PcsStep.Run → ℝ :=
fun s u =>
  ↑(Cryptix.CertiFRI.Fri.tensorNumChallenges u.W + Cryptix.CertiFRI.Fri.tensorNumChallenges u.M) *
    ((Cryptix.CertiAkita.V7.PhysicalCurve.ceiling s u.P.n + 2 * Cryptix.CertiAkita.V7.PhysicalCurve.loss s u.P.n) /
      ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorLaw.batch

/--
info: @Cryptix.CertiAkita.V7.TensorLaw.geometry : ∀ {s : Cryptix.CertiAkita.V7.Schedule}
  {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  s.Admits f.params →
    (f.actual ok).P.n ≤ s.height →
      Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth f.shape) +
            Cryptix.CertiFRI.Fri.tensorNumChallenges
              (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight f.params.logBlowup f.shape) ≤
          32 →
        Cryptix.CertiAkita.V7.TensorLaw.Geometry (f.actual ok) s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorLaw.geometry

/--
info: @Cryptix.CertiAkita.V7.TensorLaw.sampled_geometry : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
        a.batch.preamble.headers[0]? = some hdr →
          a.batch.proofs[0]? = some π →
            ∀ (ok : (Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H 0 π).Shape),
              Cryptix.CertiAkita.V7.TensorLaw.Geometry
                ((Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H 0 π).actual ok)
                (Cryptix.CertiAkita.V7.Profile.schedule sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorLaw.sampled_geometry

/--
info: Cryptix.CertiAkita.V7.TensorLaw.Geometry.size : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run) (j : ℕ),
  (u.P.ldt.domain j).card = 2 ^ (u.P.n - u.P.cum j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorLaw.Geometry.size

/--
info: Cryptix.CertiAkita.V7.TensorLaw.Geometry.size_le : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run) (j : ℕ),
  ↑(u.P.ldt.domain j).card ≤ 2 ^ u.P.n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorLaw.Geometry.size_le

/--
info: @Cryptix.CertiAkita.V7.TensorLaw.Geometry.size_eq : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {s : Cryptix.CertiAkita.V7.Schedule},
  Cryptix.CertiAkita.V7.TensorLaw.Geometry u s → ∀ (j : ℕ), (u.P.ldt.domain j).card = 2 ^ s.lb * u.P.ldt.degree j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorLaw.Geometry.size_eq

/--
info: @Cryptix.CertiAkita.V7.TensorLaw.Geometry.rate : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {s : Cryptix.CertiAkita.V7.Schedule},
  Cryptix.CertiAkita.V7.TensorLaw.Geometry u s →
    ∀ (j : ℕ), ↑(u.P.ldt.degree j) ≤ (1 / 2) ^ s.lb * ↑(u.P.ldt.domain j).card
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorLaw.Geometry.rate

/--
info: @Cryptix.CertiAkita.V7.TensorLaw.batch_le : ∀ {s : Cryptix.CertiAkita.V7.Schedule}
  {u : Cryptix.CertiAkita.V7.PcsStep.Run},
  Cryptix.CertiAkita.V7.TensorLaw.Geometry u s →
    Cryptix.CertiAkita.V7.TensorLaw.batch s u ≤ Cryptix.CertiAkita.V7.RecoverPrice.tensorRate s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorLaw.batch_le

/--
info: @Cryptix.CertiAkita.V7.TensorLaw.shifted : ∀ {s : Cryptix.CertiAkita.V7.Schedule}
  {u : Cryptix.CertiAkita.V7.PcsStep.Run},
  Cryptix.CertiAkita.V7.TensorLaw.Geometry u s →
    ∀ j ≤ u.P.rounds,
      Cryptix.CertiFRI.Tensor2DMCA (Finset.image (fun x => u.P.shift * x) (u.P.ldt.domain j)) (u.P.ldt.degree j) u.W u.M
        s.physicalTheta (Cryptix.CertiAkita.V7.TensorLaw.batch s u)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorLaw.shifted

/--
info: @Cryptix.CertiAkita.V7.TensorLaw.rate_of_bad : ∀ {s : Cryptix.CertiAkita.V7.Schedule}
  {u : Cryptix.CertiAkita.V7.PcsStep.Run} {com : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.TensorLaw.Geometry u s →
    u.BadClaims com s.physicalTheta →
      Cryptix.CertiFRI.Oracle.FractionLE
        (fun r =>
          { P := u.P, W := u.W, M := u.M, coord := u.coord, pf := u.pf, msg := u.msg, r := r, β := u.β,
                idx := u.idx }.TensorMiss
            com s.physicalTheta)
        (Cryptix.CertiAkita.V7.RecoverPrice.tensorRate s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorLaw.rate_of_bad

/--
info: @Cryptix.CertiAkita.V7.TensorLaw.rate : ∀ {s : Cryptix.CertiAkita.V7.Schedule} {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.TensorLaw.Geometry u s →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TensorLaw.event s u com)
      (Cryptix.CertiAkita.V7.RecoverPrice.tensorRate s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorLaw.rate

/--
info: 'Cryptix.CertiAkita.V7.TensorLaw.geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorLaw.geometry

/--
info: 'Cryptix.CertiAkita.V7.TensorLaw.sampled_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorLaw.sampled_geometry

/--
info: 'Cryptix.CertiAkita.V7.TensorLaw.Geometry.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorLaw.Geometry.size

/--
info: 'Cryptix.CertiAkita.V7.TensorLaw.Geometry.size_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorLaw.Geometry.size_le

/--
info: 'Cryptix.CertiAkita.V7.TensorLaw.Geometry.size_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorLaw.Geometry.size_eq

/--
info: 'Cryptix.CertiAkita.V7.TensorLaw.Geometry.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorLaw.Geometry.rate

/--
info: 'Cryptix.CertiAkita.V7.TensorLaw.batch_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorLaw.batch_le

/--
info: 'Cryptix.CertiAkita.V7.TensorLaw.shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorLaw.shifted

/--
info: 'Cryptix.CertiAkita.V7.TensorLaw.rate_of_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorLaw.rate_of_bad

/--
info: 'Cryptix.CertiAkita.V7.TensorLaw.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorLaw.rate
