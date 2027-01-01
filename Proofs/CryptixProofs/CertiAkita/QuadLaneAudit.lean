import CryptixProofs.CertiAkita.QuadFoldHonest

/-! Selected-lane probabilities on the shared digest table. -/

set_option pp.proofs true
set_option pp.proofs.threshold 4096
attribute [local irreducible] Cryptix.CertiAkita.QuadLane.price Cryptix.CertiAkita.QuadDraw.cost

/--
info: @[reducible] def Cryptix.CertiAkita.QuadLane.Target : Type :=
Cryptix.CertiFRI.P3.Digest64 → Fin 2048 → Cryptix.CertiAkita.QuadShell.Challenge
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.Target

/--
info: def Cryptix.CertiAkita.QuadLane.mark : Cryptix.CertiAkita.QuadLane.Target →
  Cryptix.CertiAkita.LinkDigest.Space → Cryptix.CertiBlake2b.Digest64 → Prop :=
fun target z d =>
  ∃ seed i, Cryptix.CertiAkita.QuadLane.addr seed i = z ∧ Cryptix.CertiAkita.QuadShell.draw d = target seed i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.mark

/--
info: @[irreducible] def Cryptix.CertiAkita.QuadLane.price : ℕ → ℝ :=
fun Q => 8 * ↑(Q + 2) ^ 2 * (1 / 2 ^ 267) + 2 / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.price

/--
info: def Cryptix.CertiAkita.QuadLane.tag : String :=
"IX.Akita.QLane01"
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.tag

/--
info: def Cryptix.CertiAkita.QuadLane.foldTag : String :=
"IX.Akita.QFold01"
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.foldTag

/--
info: def Cryptix.CertiAkita.QuadLane.message : Cryptix.CertiFRI.P3.Digest64 → Fin 2048 → ByteArray :=
fun seed i => Cryptix.CertiAkita.LinkDigest.payload [seed.toBytes, Cryptix.CertiAkita.Fp128.le 8 ↑i]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.message

/--
info: def Cryptix.CertiAkita.QuadLane.addr : Cryptix.CertiFRI.P3.Digest64 → Fin 2048 → Cryptix.CertiAkita.LinkDigest.Space :=
fun seed i =>
  { personal := Cryptix.CertiAkita.QuadLane.tag.toUTF8, message := Cryptix.CertiAkita.QuadLane.message seed i,
    personalSize := Cryptix.CertiAkita.QuadLane.addr._proof_1,
    messageBound := Cryptix.CertiAkita.QuadLane.addr._proof_2 seed i }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.addr

/--
info: def Cryptix.CertiAkita.QuadLane.embed : Cryptix.CertiFRI.P3.Digest64 × Fin 2048 ↪ Cryptix.CertiAkita.LinkDigest.Space :=
{ toFun := fun pair => Cryptix.CertiAkita.QuadLane.addr pair.1 pair.2,
  inj' := Cryptix.CertiAkita.QuadLane.embed._proof_1 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.embed

/--
info: def Cryptix.CertiAkita.QuadLane.draw : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiFRI.P3.Digest64 → Fin 2048 → Cryptix.CertiAkita.QuadShell.Challenge :=
fun H seed i => Cryptix.CertiAkita.QuadShell.draw (H (Cryptix.CertiAkita.QuadLane.addr seed i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.draw

/--
info: def Cryptix.CertiAkita.QuadLane.index : (p : Cryptix.CertiAkita.QuadRoot.Profile) → Fin p.width → Fin 2048 :=
fun p i => Fin.castLE (Cryptix.CertiAkita.QuadLane.width_le p) i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.index

/--
info: def Cryptix.CertiAkita.QuadLane.rest : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.LinkPath.Hash :=
fun H z => if Cryptix.CertiAkita.LinkCoin.tagCode z = 249 then Cryptix.CertiBlake2b.Digest64.zero else H z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.rest

/--
info: @[reducible] def Cryptix.CertiAkita.QuadLane.Pick : Type :=
Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64 → Fin 2048
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.Pick

/--
info: def Cryptix.CertiAkita.QuadLane.Chosen : (Cryptix.CertiFRI.P3.Digest64 → Fin 2048) →
  Cryptix.CertiAkita.LinkDigest.Space → Prop :=
fun index z => ∃ d, Cryptix.CertiAkita.QuadLane.addr d (index d) = z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.Chosen

/--
info: def Cryptix.CertiAkita.QuadLane.mask : Cryptix.CertiAkita.QuadLane.Pick →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.LinkPath.Hash :=
fun pick H z =>
  if Cryptix.CertiAkita.QuadLane.Chosen (pick (Cryptix.CertiAkita.QuadLane.rest H)) z then
    Cryptix.CertiBlake2b.Digest64.zero
  else H z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.mask

/--
info: def Cryptix.CertiAkita.QuadLane.Existing : Cryptix.CertiAkita.LinkDigest.Space → Prop :=
fun z =>
  Cryptix.CertiAkita.LinkCoin.tagCode z = 275 ∨
    Cryptix.CertiAkita.LinkCoin.tagCode z = 267 ∨
      Cryptix.CertiAkita.LinkCoin.tagCode z = 243 ∨
        Cryptix.CertiAkita.LinkCoin.tagCode z = 282 ∨
          Cryptix.CertiAkita.LinkCoin.tagCode z = 250 ∨
            Cryptix.CertiAkita.LinkCoin.tagCode z = 270 ∨
              Cryptix.CertiAkita.LinkCoin.tagCode z = 253 ∨ Cryptix.CertiAkita.LinkCoin.tagCode z = 271
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadLane.Existing

/--
info: Cryptix.CertiAkita.QuadLane.draw_rate : ∀ (target : Cryptix.CertiAkita.QuadLane.Target)
  (z : Cryptix.CertiAkita.LinkDigest.Space),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadLane.mark target z) (1 / 2 ^ 267)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.draw_rate

/--
info: Cryptix.CertiAkita.QuadLane.price_le : ∀ (Q : ℕ),
  Cryptix.CertiAkita.QuadLane.price Q ≤ Cryptix.CertiAkita.Qrom.Chain.price Q 1 (1 / 2 ^ 267)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.price_le

/--
info: @Cryptix.CertiAkita.QuadLane.selected_bound : ∀ {W : Type} [inst : Fintype W]
  (target : Cryptix.CertiAkita.QuadLane.Target) (seed : W → Cryptix.CertiFRI.P3.Digest64) (index : W → Fin 2048)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.QuadLane.draw H (seed w) (index w) = target (seed w) (index w)) ≤
    Cryptix.CertiAkita.QuadLane.price Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.selected_bound

/--
info: @Cryptix.CertiAkita.QuadLane.chain_bound : ∀ {W : Type} [inst : Fintype W] (target : Cryptix.CertiAkita.QuadLane.Target)
  (seed : W → Cryptix.CertiFRI.P3.Digest64) (index : W → Fin 2048)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.QuadLane.draw H (seed w) (index w) = target (seed w) (index w)) ≤
    Cryptix.CertiAkita.Qrom.Chain.price Q 1 (1 / 2 ^ 267)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.chain_bound

/--
info: @Cryptix.CertiAkita.QuadLane.profile_bound : ∀ {W : Type} [inst : Fintype W] (p : Cryptix.CertiAkita.QuadRoot.Profile)
  (target : Cryptix.CertiFRI.P3.Digest64 → Fin p.width → Cryptix.CertiAkita.QuadShell.Challenge)
  (seed : W → Cryptix.CertiFRI.P3.Digest64) (pick : W → Fin p.width)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.QuadLane.draw H (seed w) (Cryptix.CertiAkita.QuadLane.index p (pick w)) =
        target (seed w) (pick w)) ≤
    Cryptix.CertiAkita.QuadLane.price Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.profile_bound

/--
info: Cryptix.CertiAkita.QuadLane.message_size : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) (i : Fin 2048),
  (Cryptix.CertiAkita.QuadLane.message seed i).size = 88
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.message_size

/--
info: Cryptix.CertiAkita.QuadLane.addr_tag : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 2048),
  (Cryptix.CertiAkita.QuadLane.addr d i).personal = Cryptix.CertiAkita.QuadLane.tag.toUTF8
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.addr_tag

/--
info: Cryptix.CertiAkita.QuadLane.addr_blocks : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 2048),
  Cryptix.CertiAkita.LinkCoin.Calls.blocks (Cryptix.CertiAkita.QuadLane.addr d i) = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.addr_blocks

/--
info: @Cryptix.CertiAkita.QuadLane.index_injective : ∀ {i j : Fin 2048},
  Cryptix.CertiAkita.Fp128.le 8 ↑i = Cryptix.CertiAkita.Fp128.le 8 ↑j → i = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.index_injective

/--
info: @Cryptix.CertiAkita.QuadLane.addr_injective : ∀ {d e : Cryptix.CertiFRI.P3.Digest64} {i j : Fin 2048},
  Cryptix.CertiAkita.QuadLane.addr d i = Cryptix.CertiAkita.QuadLane.addr e j → d = e ∧ i = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.addr_injective

/--
info: Cryptix.CertiAkita.QuadLane.addr_blake : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 2048),
  Cryptix.CertiAkita.LinkDigest.blake (Cryptix.CertiAkita.QuadLane.addr d i) =
    Cryptix.CertiAkita.LinkDigest.toDigest
      (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.QLane01" [d.toBytes, Cryptix.CertiAkita.Fp128.le 8 ↑i])
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.addr_blake

/--
info: Cryptix.CertiAkita.QuadLane.draw_blake : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 2048),
  Cryptix.CertiAkita.QuadLane.draw Cryptix.CertiAkita.LinkDigest.blake d i =
    Cryptix.CertiAkita.QuadShell.draw
      (Cryptix.CertiAkita.LinkDigest.toDigest
        (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.QLane01" [d.toBytes, Cryptix.CertiAkita.Fp128.le 8 ↑i]))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.draw_blake

/--
info: Cryptix.CertiAkita.QuadLane.width_le : ∀ (p : Cryptix.CertiAkita.QuadRoot.Profile), p.width ≤ 2048
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.width_le

/--
info: @Cryptix.CertiAkita.QuadLane.addr_profile : ∀ {p : Cryptix.CertiAkita.QuadRoot.Profile}
  {d e : Cryptix.CertiFRI.P3.Digest64} {i j : Fin p.width},
  Cryptix.CertiAkita.QuadLane.addr d (Cryptix.CertiAkita.QuadLane.index p i) =
      Cryptix.CertiAkita.QuadLane.addr e (Cryptix.CertiAkita.QuadLane.index p j) →
    d = e ∧ i = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.addr_profile

/--
info: @Cryptix.CertiAkita.QuadLane.conditional_bound : ∀ {W : Type} [inst : Fintype W]
  (target : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.QuadLane.Target)
  (seed : W → Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64) (index : W → Fin 2048)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.QuadLane.draw H (seed w (Cryptix.CertiAkita.QuadLane.rest H)) (index w) =
        target (Cryptix.CertiAkita.QuadLane.rest H) (seed w (Cryptix.CertiAkita.QuadLane.rest H)) (index w)) ≤
    Cryptix.CertiAkita.QuadLane.price Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.conditional_bound

/--
info: Cryptix.CertiAkita.QuadLane.rest_lane : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64)
  (i : Fin 2048),
  Cryptix.CertiAkita.QuadLane.rest H (Cryptix.CertiAkita.QuadLane.addr d i) = Cryptix.CertiBlake2b.Digest64.zero
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.rest_lane

/--
info: Cryptix.CertiAkita.QuadLane.fold_rest : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  {z : Cryptix.CertiAkita.LinkDigest.Space},
  z.personal = Cryptix.CertiAkita.QuadLane.foldTag.toUTF8 → Cryptix.CertiAkita.QuadLane.rest H z = H z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.fold_rest

/--
info: Cryptix.CertiAkita.QuadLane.rest_existing : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  {z : Cryptix.CertiAkita.LinkDigest.Space},
  Cryptix.CertiAkita.QuadLane.Existing z → Cryptix.CertiAkita.QuadLane.rest H z = H z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.rest_existing

/--
info: Cryptix.CertiAkita.QuadLane.root_rest : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.QuadRoot.oracle (Cryptix.CertiAkita.QuadLane.rest H) = Cryptix.CertiAkita.QuadRoot.oracle H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.root_rest

/--
info: Cryptix.CertiAkita.QuadLane.rest_parent : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  (k : Cryptix.CertiAkita.QuadPath.Key),
  Cryptix.CertiAkita.QuadLane.rest H (Cryptix.CertiAkita.QuadPath.parent k) = H (Cryptix.CertiAkita.QuadPath.parent k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.rest_parent

/--
info: Cryptix.CertiAkita.QuadLane.rest_sign : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiBlake2b.Digest64)
  (i : Fin 262144),
  Cryptix.CertiAkita.QuadLane.rest H (Cryptix.CertiAkita.LinkCoin.signPlace d i) =
    H (Cryptix.CertiAkita.LinkCoin.signPlace d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.rest_sign

/--
info: Cryptix.CertiAkita.QuadLane.rest_draw : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiBlake2b.Digest64)
  (i : ℕ),
  Cryptix.CertiAkita.QuadLane.rest H (Cryptix.CertiAkita.QuadPath.drawPlace d i) =
    H (Cryptix.CertiAkita.QuadPath.drawPlace d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.rest_draw

/--
info: Cryptix.CertiAkita.QuadLane.rest_session : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.QuadLane.rest H (Cryptix.CertiAkita.QuadPath.sessionPlace r d) =
    H (Cryptix.CertiAkita.QuadPath.sessionPlace r d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.rest_session

/--
info: Cryptix.CertiAkita.QuadLane.channel_rest : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.QuadPath.channel (Cryptix.CertiAkita.QuadLane.rest H) = Cryptix.CertiAkita.QuadPath.channel H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.channel_rest

/--
info: @Cryptix.CertiAkita.QuadLane.masked_bound : ∀ {W : Type} [inst : Fintype W] (pick : Cryptix.CertiAkita.QuadLane.Pick)
  (target : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.QuadLane.Target)
  (seed : W → Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      have d := seed w (Cryptix.CertiAkita.QuadLane.rest H);
      have i := pick (Cryptix.CertiAkita.QuadLane.rest H) d;
      Cryptix.CertiAkita.QuadLane.draw H d i = target (Cryptix.CertiAkita.QuadLane.mask pick H) d i) ≤
    Cryptix.CertiAkita.QuadLane.price Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.masked_bound

/--
info: Cryptix.CertiAkita.QuadLane.chosen_iff : ∀ (index : Cryptix.CertiFRI.P3.Digest64 → Fin 2048)
  (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 2048),
  Cryptix.CertiAkita.QuadLane.Chosen index (Cryptix.CertiAkita.QuadLane.addr d i) ↔ i = index d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.chosen_iff

/--
info: @Cryptix.CertiAkita.QuadLane.Chosen.code : ∀ {index : Cryptix.CertiFRI.P3.Digest64 → Fin 2048}
  {z : Cryptix.CertiAkita.LinkDigest.Space},
  Cryptix.CertiAkita.QuadLane.Chosen index z → Cryptix.CertiAkita.LinkCoin.tagCode z = 249
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.Chosen.code

/--
info: Cryptix.CertiAkita.QuadLane.mask_off : ∀ (pick : Cryptix.CertiAkita.QuadLane.Pick)
  (H : Cryptix.CertiAkita.LinkPath.Hash) {z : Cryptix.CertiAkita.LinkDigest.Space},
  Cryptix.CertiAkita.LinkCoin.tagCode z ≠ 249 → Cryptix.CertiAkita.QuadLane.mask pick H z = H z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.mask_off

/--
info: Cryptix.CertiAkita.QuadLane.rest_mask : ∀ (pick : Cryptix.CertiAkita.QuadLane.Pick)
  (H : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.QuadLane.rest (Cryptix.CertiAkita.QuadLane.mask pick H) = Cryptix.CertiAkita.QuadLane.rest H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.rest_mask

/--
info: Cryptix.CertiAkita.QuadLane.mask_self : ∀ (pick : Cryptix.CertiAkita.QuadLane.Pick)
  (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.QuadLane.mask pick H
      (Cryptix.CertiAkita.QuadLane.addr d (pick (Cryptix.CertiAkita.QuadLane.rest H) d)) =
    Cryptix.CertiBlake2b.Digest64.zero
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.mask_self

/--
info: Cryptix.CertiAkita.QuadLane.mask_other : ∀ (pick : Cryptix.CertiAkita.QuadLane.Pick)
  (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 2048),
  i ≠ pick (Cryptix.CertiAkita.QuadLane.rest H) d →
    Cryptix.CertiAkita.QuadLane.mask pick H (Cryptix.CertiAkita.QuadLane.addr d i) =
      H (Cryptix.CertiAkita.QuadLane.addr d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.mask_other

/--
info: Cryptix.CertiAkita.QuadLane.lane_code : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 2048),
  Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.QuadLane.addr d i) = 249
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.lane_code

/--
info: @Cryptix.CertiAkita.QuadLane.fold_code : ∀ {z : Cryptix.CertiAkita.LinkDigest.Space},
  z.personal = Cryptix.CertiAkita.QuadLane.foldTag.toUTF8 → Cryptix.CertiAkita.LinkCoin.tagCode z = 251
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.fold_code

/--
info: Cryptix.CertiAkita.QuadLane.lane_ne_fold : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 2048)
  {z : Cryptix.CertiAkita.LinkDigest.Space},
  z.personal = Cryptix.CertiAkita.QuadLane.foldTag.toUTF8 → Cryptix.CertiAkita.QuadLane.addr d i ≠ z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.lane_ne_fold

/--
info: Cryptix.CertiAkita.QuadLane.existing_root : ∀ (k : Cryptix.CertiAkita.QuadRoot.Key),
  Cryptix.CertiAkita.QuadLane.Existing (Cryptix.CertiAkita.QuadRoot.address k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.existing_root

/--
info: Cryptix.CertiAkita.QuadLane.existing_parent : ∀ (a : Cryptix.CertiAkita.QuadPath.Key),
  Cryptix.CertiAkita.QuadLane.Existing (Cryptix.CertiAkita.QuadPath.parent a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.existing_parent

/--
info: Cryptix.CertiAkita.QuadLane.existing_draw : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : ℕ),
  Cryptix.CertiAkita.QuadLane.Existing (Cryptix.CertiAkita.QuadPath.drawPlace d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.existing_draw

/--
info: Cryptix.CertiAkita.QuadLane.existing_session : ∀ (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.QuadLane.Existing (Cryptix.CertiAkita.QuadPath.sessionPlace r d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.existing_session

/--
info: Cryptix.CertiAkita.QuadLane.existing_gold : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 80),
  Cryptix.CertiAkita.QuadLane.Existing (Cryptix.CertiAkita.LinkCoin.goldPlace d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.existing_gold

/--
info: Cryptix.CertiAkita.QuadLane.existing_sign : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 262144),
  Cryptix.CertiAkita.QuadLane.Existing (Cryptix.CertiAkita.LinkCoin.signPlace d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.existing_sign

/--
info: Cryptix.CertiAkita.QuadLane.existing_place : ∀ (x : Cryptix.CertiAkita.QuadPath.Addr),
  Cryptix.CertiAkita.QuadLane.Existing (Cryptix.CertiAkita.QuadPath.place x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.existing_place

/--
info: Cryptix.CertiAkita.QuadLane.existing_post : ∀ (x : Cryptix.CertiAkita.QuadPath.PostAddr),
  Cryptix.CertiAkita.QuadLane.Existing (Cryptix.CertiAkita.QuadPath.postPlace x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.existing_post

/--
info: Cryptix.CertiAkita.QuadLane.lane_fresh : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 2048),
  ¬Cryptix.CertiAkita.QuadLane.Existing (Cryptix.CertiAkita.QuadLane.addr d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.lane_fresh

/--
info: @Cryptix.CertiAkita.QuadLane.fold_fresh : ∀ {z : Cryptix.CertiAkita.LinkDigest.Space},
  z.personal = Cryptix.CertiAkita.QuadLane.foldTag.toUTF8 → ¬Cryptix.CertiAkita.QuadLane.Existing z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.fold_fresh

/--
info: @Cryptix.CertiAkita.QuadLane.off_lanes : ∀ {z : Cryptix.CertiAkita.LinkDigest.Space},
  Cryptix.CertiAkita.QuadLane.Existing z → z ∉ Set.range ⇑Cryptix.CertiAkita.QuadLane.embed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.off_lanes

/--
info: @Cryptix.CertiAkita.QuadLane.off_fold : ∀ {x z : Cryptix.CertiAkita.LinkDigest.Space},
  Cryptix.CertiAkita.QuadLane.Existing x → z.personal = Cryptix.CertiAkita.QuadLane.foldTag.toUTF8 → x ≠ z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadLane.off_fold

/--
info: 'Cryptix.CertiAkita.QuadLane.draw_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.draw_rate

/--
info: 'Cryptix.CertiAkita.QuadLane.price_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.price_le

/--
info: 'Cryptix.CertiAkita.QuadLane.selected_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.selected_bound

/--
info: 'Cryptix.CertiAkita.QuadLane.chain_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.chain_bound

/--
info: 'Cryptix.CertiAkita.QuadLane.profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.profile_bound

/--
info: 'Cryptix.CertiAkita.QuadLane.message_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.message_size

/--
info: 'Cryptix.CertiAkita.QuadLane.addr_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.addr_tag

/--
info: 'Cryptix.CertiAkita.QuadLane.addr_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.addr_blocks

/--
info: 'Cryptix.CertiAkita.QuadLane.index_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.index_injective

/--
info: 'Cryptix.CertiAkita.QuadLane.addr_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.addr_injective

/--
info: 'Cryptix.CertiAkita.QuadLane.addr_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.addr_blake

/--
info: 'Cryptix.CertiAkita.QuadLane.draw_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.draw_blake

/--
info: 'Cryptix.CertiAkita.QuadLane.width_le' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.width_le

/--
info: 'Cryptix.CertiAkita.QuadLane.addr_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.addr_profile

/--
info: 'Cryptix.CertiAkita.QuadLane.conditional_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.conditional_bound

/--
info: 'Cryptix.CertiAkita.QuadLane.rest_lane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.rest_lane

/--
info: 'Cryptix.CertiAkita.QuadLane.fold_rest' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.fold_rest

/--
info: 'Cryptix.CertiAkita.QuadLane.rest_existing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.rest_existing

/--
info: 'Cryptix.CertiAkita.QuadLane.root_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.root_rest

/--
info: 'Cryptix.CertiAkita.QuadLane.rest_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.rest_parent

/--
info: 'Cryptix.CertiAkita.QuadLane.rest_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.rest_sign

/--
info: 'Cryptix.CertiAkita.QuadLane.rest_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.rest_draw

/--
info: 'Cryptix.CertiAkita.QuadLane.rest_session' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.rest_session

/--
info: 'Cryptix.CertiAkita.QuadLane.channel_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.channel_rest

/--
info: 'Cryptix.CertiAkita.QuadLane.masked_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.masked_bound

/--
info: 'Cryptix.CertiAkita.QuadLane.chosen_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.chosen_iff

/--
info: 'Cryptix.CertiAkita.QuadLane.Chosen.code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.Chosen.code

/--
info: 'Cryptix.CertiAkita.QuadLane.mask_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.mask_off

/--
info: 'Cryptix.CertiAkita.QuadLane.rest_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.rest_mask

/--
info: 'Cryptix.CertiAkita.QuadLane.mask_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.mask_self

/--
info: 'Cryptix.CertiAkita.QuadLane.mask_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.mask_other

/--
info: 'Cryptix.CertiAkita.QuadLane.lane_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.lane_code

/--
info: 'Cryptix.CertiAkita.QuadLane.fold_code' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.fold_code

/--
info: 'Cryptix.CertiAkita.QuadLane.lane_ne_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.lane_ne_fold

/--
info: 'Cryptix.CertiAkita.QuadLane.existing_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.existing_root

/--
info: 'Cryptix.CertiAkita.QuadLane.existing_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.existing_parent

/--
info: 'Cryptix.CertiAkita.QuadLane.existing_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.existing_draw

/--
info: 'Cryptix.CertiAkita.QuadLane.existing_session' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.existing_session

/--
info: 'Cryptix.CertiAkita.QuadLane.existing_gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.existing_gold

/--
info: 'Cryptix.CertiAkita.QuadLane.existing_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.existing_sign

/--
info: 'Cryptix.CertiAkita.QuadLane.existing_place' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.existing_place

/--
info: 'Cryptix.CertiAkita.QuadLane.existing_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.existing_post

/--
info: 'Cryptix.CertiAkita.QuadLane.lane_fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.lane_fresh

/--
info: 'Cryptix.CertiAkita.QuadLane.fold_fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.fold_fresh

/--
info: 'Cryptix.CertiAkita.QuadLane.off_lanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.off_lanes

/--
info: 'Cryptix.CertiAkita.QuadLane.off_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadLane.off_fold
