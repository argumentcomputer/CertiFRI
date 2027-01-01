import CryptixProofs.CertiAkita.QuadCalls

/-! Finite digest support for the complete request. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.QuadCalls.Access : Cryptix.CertiAkita.LinkPath.Hash →
  ℕ → ℕ → (Cryptix.CertiAkita.LinkPath.Hash → Prop) → Prop :=
fun H n k P =>
  ∃ xs,
    xs.length = n ∧
      (List.map Cryptix.CertiAkita.LinkCoin.Calls.blocks xs).sum = k ∧
        ∀ (G : Cryptix.CertiAkita.LinkPath.Hash), (∀ q ∈ xs, G q = H q) → P G
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCalls.Access

/--
info: def Cryptix.CertiAkita.QuadCalls.address : Cryptix.CertiBlake2b.Digest64 →
  Bool → {n : ℕ} → n ≤ 65536 → Fin (2 * n) → Cryptix.CertiAkita.LinkDigest.Space :=
fun seed side {n} size j =>
  Cryptix.CertiAkita.LinkCoin.signPlace seed
    (Cryptix.CertiAkita.LinkCoin.signIndex side ⟨↑j / 2, Cryptix.CertiAkita.QuadCalls.address._proof_3 size j⟩
      ⟨↑j % 2, Cryptix.CertiAkita.QuadCalls.address._proof_4 j⟩)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCalls.address

/--
info: def Cryptix.CertiAkita.QuadCalls.Supported : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.QuadCheck.Packet →
        Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Cryptix.CertiAkita.QuadKernel.Checked → Prop :=
fun H A x b o c =>
  ∃ s,
    s.card ≤ 262294 ∧
      ∑ z ∈ s, Cryptix.CertiAkita.LinkCoin.Calls.blocks z ≤ 270661 ∧
        (c.header.nv = 30 → s.card ≤ 131218 ∧ ∑ z ∈ s, Cryptix.CertiAkita.LinkCoin.Calls.blocks z ≤ 139583) ∧
          ∀ (G : Cryptix.CertiAkita.LinkPath.Hash),
            (∀ q ∈ s, G q = H q) →
              Cryptix.CertiAkita.QuadCheck.reduceWith A (Cryptix.CertiAkita.QuadPath.channel G) x b = some (o, c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCalls.Supported

/--
info: @Cryptix.CertiAkita.QuadCalls.header : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header},
  Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t →
    Cryptix.CertiAkita.QuadCalls.Access H 85 ((379 + air.size) / 128 + 225) fun G =>
      Cryptix.CertiAkita.QuadWire.header? (Cryptix.CertiAkita.QuadPath.channel G) nv ctx root air wire = some t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.header

/--
info: @Cryptix.CertiAkita.QuadCalls.rounds : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {wire : ByteArray}
  {t : Cryptix.CertiAkita.QuadWire.Header},
  wire.size = Cryptix.CertiAkita.QuadWire.size t.nv →
    t.nv ≤ 32 →
      ∀ {j : ℕ},
        j ≤ t.nv →
          ∀ {u : Cryptix.CertiAkita.QuadWire.Progress},
            Cryptix.CertiAkita.QuadPath.prefix? H wire t j = some u →
              Cryptix.CertiAkita.QuadCalls.Access H (2 * j) (3 * j) fun G =>
                Cryptix.CertiAkita.QuadPath.prefix? G wire t j = some u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.rounds

/--
info: @Cryptix.CertiAkita.QuadCalls.Access.and : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {n k m l : ℕ}
  {P R : Cryptix.CertiAkita.LinkPath.Hash → Prop},
  Cryptix.CertiAkita.QuadCalls.Access H n k P →
    Cryptix.CertiAkita.QuadCalls.Access H m l R →
      Cryptix.CertiAkita.QuadCalls.Access H (n + m) (k + l) fun G => P G ∧ R G
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.Access.and

/--
info: @Cryptix.CertiAkita.QuadCalls.Access.map : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {n k : ℕ}
  {P R : Cryptix.CertiAkita.LinkPath.Hash → Prop},
  Cryptix.CertiAkita.QuadCalls.Access H n k P →
    (∀ (G : Cryptix.CertiAkita.LinkPath.Hash), P G → R G) → Cryptix.CertiAkita.QuadCalls.Access H n k R
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.Access.map

/--
info: Cryptix.CertiAkita.QuadCalls.single : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (q : Cryptix.CertiAkita.LinkDigest.Space)
  (k : ℕ), Cryptix.CertiAkita.LinkCoin.Calls.blocks q = k → Cryptix.CertiAkita.QuadCalls.Access H 1 k fun G => G q = H q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.single

/--
info: Cryptix.CertiAkita.QuadCalls.row : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (n : ℕ)
  (qs : Fin n → Cryptix.CertiAkita.LinkDigest.Space),
  (∀ (i : Fin n), Cryptix.CertiAkita.LinkCoin.Calls.blocks (qs i) = 1) →
    Cryptix.CertiAkita.QuadCalls.Access H n n fun G => ∀ (i : Fin n), G (qs i) = H (qs i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.row

/--
info: @Cryptix.CertiAkita.QuadCalls.seed : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header},
  Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t →
    Cryptix.CertiAkita.QuadCalls.Access H 1 ((379 + air.size) / 128 + 1) fun G =>
      (Cryptix.CertiAkita.QuadPath.channel G).seed ctx root air t.nonce = t.seed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.seed

/--
info: @Cryptix.CertiAkita.QuadCalls.bind : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header},
  Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t →
    Cryptix.CertiAkita.QuadCalls.Access H 1 141 fun G =>
      (Cryptix.CertiAkita.QuadPath.channel G).bind t.seed (wire.extract 4 Cryptix.CertiAkita.QuadWire.first) = t.state
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.bind

/--
info: Cryptix.CertiAkita.QuadCalls.gold : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.QuadCalls.Access H 80 80 fun G =>
    (Cryptix.CertiAkita.QuadPath.channel G).gold d = (Cryptix.CertiAkita.QuadPath.channel H).gold d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.gold

/--
info: Cryptix.CertiAkita.QuadCalls.draw_blocks : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : ℕ),
  Cryptix.CertiAkita.LinkCoin.Calls.blocks (Cryptix.CertiAkita.QuadPath.drawPlace d i) = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.draw_blocks

/--
info: Cryptix.CertiAkita.QuadCalls.post : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.QuadCalls.Access H 3 3 fun G =>
    Cryptix.CertiAkita.QuadPath.postView G (Cryptix.CertiAkita.LinkDigest.toDigest d) =
      Cryptix.CertiAkita.QuadPath.postView H (Cryptix.CertiAkita.LinkDigest.toDigest d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.post

/--
info: Cryptix.CertiAkita.QuadCalls.session : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.QuadCalls.Access H 1 2 fun G =>
    (Cryptix.CertiAkita.QuadPath.channel G).session r d = (Cryptix.CertiAkita.QuadPath.channel H).session r d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.session

/--
info: Cryptix.CertiAkita.QuadCalls.bank : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (seed : Cryptix.CertiFRI.P3.Digest64)
  (side : Bool),
  ∀ n ≤ 65536,
    Cryptix.CertiAkita.QuadCalls.Access H (2 * n) (2 * n) fun G =>
      ∀ (i : Fin n),
        (Cryptix.CertiAkita.QuadPath.channel G).signs seed side.toNat ↑i =
          (Cryptix.CertiAkita.QuadPath.channel H).signs seed side.toNat ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.bank

/--
info: Cryptix.CertiAkita.QuadCalls.weight : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (t : Cryptix.CertiAkita.QuadWire.Header)
  (a : Cryptix.CertiAkita.LinkAxis.Axes),
  t.nv = 30 ∨ t.nv = 32 →
    Cryptix.CertiAkita.QuadCalls.Access H (4 * 2 ^ (t.nv / 2)) (4 * 2 ^ (t.nv / 2)) fun G =>
      Cryptix.CertiAkita.QuadWeight.kernel (Cryptix.CertiAkita.QuadPath.channel G) t a =
        Cryptix.CertiAkita.QuadWeight.kernel (Cryptix.CertiAkita.QuadPath.channel H) t a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.weight

/--
info: @Cryptix.CertiAkita.QuadCalls.factor : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {t : Cryptix.CertiAkita.QuadWire.Header}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} {pt : Array Cryptix.CertiAkita.QuadField.E}
  {v : Cryptix.CertiAkita.QuadField.E},
  t.nv = 30 ∨ t.nv = 32 →
    Cryptix.CertiAkita.QuadKernel.factor? (Cryptix.CertiAkita.QuadPath.channel H) t a pt = some v →
      Cryptix.CertiAkita.QuadCalls.Access H (4 * 2 ^ (t.nv / 2)) (4 * 2 ^ (t.nv / 2)) fun G =>
        Cryptix.CertiAkita.QuadKernel.factor? (Cryptix.CertiAkita.QuadPath.channel G) t a pt = some v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.factor

/--
info: @Cryptix.CertiAkita.QuadCalls.stable : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadCheck.Packet}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadGame.Run A x b H o c a →
    Cryptix.CertiAkita.QuadCalls.Access H (86 + 4 * 2 ^ (c.header.nv / 2) + 2 * c.header.nv)
      ((379 + b.air.size) / 128 + 227 + 4 * 2 ^ (c.header.nv / 2) + 3 * c.header.nv) fun G =>
      Cryptix.CertiAkita.QuadCheck.reduceWith A (Cryptix.CertiAkita.QuadPath.channel G) x b = some (o, c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.stable

/--
info: @Cryptix.CertiAkita.QuadCalls.supported : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadCheck.Packet} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {c : Cryptix.CertiAkita.QuadKernel.Checked},
  Cryptix.CertiAkita.QuadCheck.reduceWith A (Cryptix.CertiAkita.QuadPath.channel H) x b = some (o, c) →
    Cryptix.CertiAkita.QuadCalls.Supported H A x b o c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.supported

/--
info: @Cryptix.CertiAkita.QuadCalls.supported_of_run : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadCheck.Packet} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {c : Cryptix.CertiAkita.QuadKernel.Checked} {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadGame.Run A x b H o c a → Cryptix.CertiAkita.QuadCalls.Supported H A x b o c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCalls.supported_of_run

/--
info: 'Cryptix.CertiAkita.QuadCalls.header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.header

/--
info: 'Cryptix.CertiAkita.QuadCalls.rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.rounds

/--
info: 'Cryptix.CertiAkita.QuadCalls.Access.and' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.Access.and

/--
info: 'Cryptix.CertiAkita.QuadCalls.Access.map' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.Access.map

/--
info: 'Cryptix.CertiAkita.QuadCalls.single' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.single

/--
info: 'Cryptix.CertiAkita.QuadCalls.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.row

/--
info: 'Cryptix.CertiAkita.QuadCalls.seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.seed

/--
info: 'Cryptix.CertiAkita.QuadCalls.bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.bind

/--
info: 'Cryptix.CertiAkita.QuadCalls.gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.gold

/--
info: 'Cryptix.CertiAkita.QuadCalls.draw_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.draw_blocks

/--
info: 'Cryptix.CertiAkita.QuadCalls.post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.post

/--
info: 'Cryptix.CertiAkita.QuadCalls.session' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.session

/--
info: 'Cryptix.CertiAkita.QuadCalls.bank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.bank

/--
info: 'Cryptix.CertiAkita.QuadCalls.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.weight

/--
info: 'Cryptix.CertiAkita.QuadCalls.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.factor

/--
info: 'Cryptix.CertiAkita.QuadCalls.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.stable

/--
info: 'Cryptix.CertiAkita.QuadCalls.supported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.supported

/--
info: 'Cryptix.CertiAkita.QuadCalls.supported_of_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCalls.supported_of_run
