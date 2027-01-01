import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkCoin

/-! Input separation and sampling in the common digest table. -/

set_option pp.proofs true
attribute [local irreducible] Cryptix.CertiAkita.LinkPath.cost Cryptix.CertiAkita.LinkCoin.cost

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCoin.Side : {k : ℕ} → Cryptix.CertiAkita.LinkCoin.Stream k → Type :=
fun {k} s => Cryptix.CertiAkita.Qrom.Restriction.Extra s.embed → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Side

/--
info: def Cryptix.CertiAkita.LinkCoin.On : {k : ℕ} →
  Cryptix.CertiAkita.LinkCoin.Stream k →
    Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.Qrom.Chain.Oracle Cryptix.CertiAkita.LinkDigest.Key k :=
fun {k} s H => H ∘ ⇑s.embed
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.On

/--
info: def Cryptix.CertiAkita.LinkCoin.prior : {k : ℕ} →
  (s : Cryptix.CertiAkita.LinkCoin.Stream k) → Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.LinkCoin.Side s :=
fun {k} s H z => H ↑z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.prior

/--
info: def Cryptix.CertiAkita.LinkCoin.Hit : {k : ℕ} →
  (s : Cryptix.CertiAkita.LinkCoin.Stream k) →
    (Cryptix.CertiAkita.LinkCoin.Side s →
        List Cryptix.CertiAkita.LinkDigest.Key → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) →
      Cryptix.CertiAkita.Qrom.Chain.Steps Cryptix.CertiAkita.LinkDigest.Key →
        Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun {k} s test fs start H =>
  have p := Cryptix.CertiAkita.Qrom.Chain.book (Cryptix.CertiAkita.LinkCoin.On s H) fs [] start;
  test (Cryptix.CertiAkita.LinkCoin.prior s H) p.1 (s.view H p.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Hit

/--
info: def Cryptix.CertiAkita.LinkCoin.sessionPlace : Cryptix.CertiFRI.P3.Digest64 →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.LinkDigest.Space :=
fun r d =>
  { personal := "IX.Akita.LOpen01".toUTF8, message := Cryptix.CertiAkita.LinkDigest.payload [r.toBytes, d.toBytes],
    personalSize := Cryptix.CertiAkita.LinkCoin.sessionPlace._proof_1,
    messageBound := Cryptix.CertiAkita.LinkCoin.sessionPlace._proof_2 r d }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.sessionPlace

/--
info: def Cryptix.CertiAkita.LinkCoin.fields : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.LinkGame.Fields :=
fun H =>
  {
    gold := fun seed i =>
      if hi : i < 5 then
        Cryptix.CertiAkita.LinkCoin.gold
          (Cryptix.CertiAkita.LinkCoin.goldStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest seed)) ⟨i, hi⟩
      else Cryptix.CertiAkita.LinkWire.gold? seed i,
    draw := fun state i =>
      if hi : i < 3 then
        Cryptix.CertiAkita.LinkCoin.post
          (Cryptix.CertiAkita.LinkCoin.postStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest state)) ⟨i, hi⟩
      else Cryptix.CertiAkita.LinkWire.draw? state i,
    session := fun root state =>
      Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.LinkCoin.sessionPlace root state)) }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.fields

/--
info: def Cryptix.CertiAkita.LinkCoin.d0 : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.LinkPath.Input → Cryptix.CertiBlake2b.Digest64 :=
fun H p => Cryptix.CertiAkita.LinkPath.seedHash p (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.d0

/--
info: def Cryptix.CertiAkita.LinkCoin.d1 : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.LinkPath.Input → Cryptix.CertiBlake2b.Digest64 :=
fun H p => Cryptix.CertiAkita.LinkPath.state p (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.d1

/--
info: def Cryptix.CertiAkita.LinkCoin.boundKey : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.LinkPath.Input → Cryptix.CertiAkita.LinkDigest.Bind :=
fun H p => { seed := Cryptix.CertiAkita.LinkCoin.d0 H p, reports := p.reports, size := p.size }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.boundKey

/--
info: def Cryptix.CertiAkita.LinkCoin.fill : {D : Type} →
  (e : D ↪ Cryptix.CertiAkita.LinkDigest.Space) →
    (Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiBlake2b.Digest64) → Cryptix.CertiAkita.LinkPath.Hash :=
fun {D} e G => Cryptix.CertiAkita.Qrom.Restriction.splice e (fun x => Cryptix.CertiBlake2b.Digest64.zero) G
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.fill

/--
info: def Cryptix.CertiAkita.LinkCoin.parent : Cryptix.CertiAkita.LinkDigest.Key → Cryptix.CertiAkita.LinkDigest.Space :=
fun k => Cryptix.CertiAkita.LinkDigest.place (Sum.inl k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.parent

/--
info: def Cryptix.CertiAkita.LinkCoin.counter : Cryptix.CertiBlake2b.Digest64 → ℕ → ℕ → ByteArray :=
fun d j i =>
  Cryptix.CertiAkita.LinkDigest.payload [d.toBytes, Cryptix.CertiAkita.Fp128.le 4 j, Cryptix.CertiAkita.Fp128.le 4 i]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.counter

/--
info: def Cryptix.CertiAkita.LinkCoin.address : (tag : String) →
  tag.toUTF8.size = 16 → Cryptix.CertiBlake2b.Digest64 → ℕ → Cryptix.CertiAkita.LinkDigest.Space :=
fun tag len d i =>
  { personal := tag.toUTF8, message := Cryptix.CertiAkita.LinkCoin.counter d (i / 16) (i % 16), personalSize := len,
    messageBound := Cryptix.CertiAkita.LinkCoin.address._proof_1 d i }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.address

/--
info: def Cryptix.CertiAkita.LinkCoin.goldPlace : Cryptix.CertiBlake2b.Digest64 →
  Fin 80 → Cryptix.CertiAkita.LinkDigest.Space :=
fun d i => Cryptix.CertiAkita.LinkCoin.address "IX.Akita.LGold01" Cryptix.CertiAkita.LinkCoin.goldPlace._proof_1 d ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.goldPlace

/--
info: def Cryptix.CertiAkita.LinkCoin.postPlace : Cryptix.CertiBlake2b.Digest64 →
  Fin 48 → Cryptix.CertiAkita.LinkDigest.Space :=
fun d i => Cryptix.CertiAkita.LinkCoin.address "IX.Akita.LDraw01" Cryptix.CertiAkita.LinkCoin.postPlace._proof_1 d ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.postPlace

/--
info: def Cryptix.CertiAkita.LinkCoin.code : ByteArray → ℕ :=
fun v => (v[10]?.getD 0).toNat * 2 + (v[11]?.getD 0).toNat
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.code

/--
info: def Cryptix.CertiAkita.LinkCoin.tagCode : Cryptix.CertiAkita.LinkDigest.Space → ℕ :=
fun v => Cryptix.CertiAkita.LinkCoin.code v.personal
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.tagCode

/--
info: structure Cryptix.CertiAkita.LinkCoin.Stream (k : ℕ) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.LinkCoin.Stream.label : Cryptix.CertiBlake2b.Digest64 →
      Fin (k + 1) → Cryptix.CertiAkita.LinkDigest.Space
  Cryptix.CertiAkita.LinkCoin.Stream.injective : ∀ {d e : Cryptix.CertiBlake2b.Digest64} {i j : Fin (k + 1)},
      self.label d i = self.label e j → d = e ∧ i = j
  Cryptix.CertiAkita.LinkCoin.Stream.apart : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin (k + 1))
      (a : Cryptix.CertiAkita.LinkDigest.Key), self.label d i ≠ Cryptix.CertiAkita.LinkCoin.parent a
constructor:
  Cryptix.CertiAkita.LinkCoin.Stream.mk {k : ℕ}
    (label : Cryptix.CertiBlake2b.Digest64 → Fin (k + 1) → Cryptix.CertiAkita.LinkDigest.Space)
    (injective : ∀ {d e : Cryptix.CertiBlake2b.Digest64} {i j : Fin (k + 1)}, label d i = label e j → d = e ∧ i = j)
    (apart :
      ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin (k + 1)) (a : Cryptix.CertiAkita.LinkDigest.Key),
        label d i ≠ Cryptix.CertiAkita.LinkCoin.parent a) :
    Cryptix.CertiAkita.LinkCoin.Stream k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Stream

/--
info: def Cryptix.CertiAkita.LinkCoin.goldStream : Cryptix.CertiAkita.LinkCoin.Stream 79 :=
{ label := Cryptix.CertiAkita.LinkCoin.goldPlace, injective := fun {d e} {i j} => Cryptix.CertiAkita.LinkCoin.gold_inj,
  apart := Cryptix.CertiAkita.LinkCoin.goldStream._proof_2 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.goldStream

/--
info: def Cryptix.CertiAkita.LinkCoin.postStream : Cryptix.CertiAkita.LinkCoin.Stream 47 :=
{ label := Cryptix.CertiAkita.LinkCoin.postPlace, injective := fun {d e} {i j} => Cryptix.CertiAkita.LinkCoin.post_inj,
  apart := Cryptix.CertiAkita.LinkCoin.postStream._proof_2 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.postStream

/--
info: def Cryptix.CertiAkita.LinkCoin.Stream.view : {k : ℕ} →
  Cryptix.CertiAkita.LinkCoin.Stream k →
    Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.Qrom.Chain.Row k :=
fun {k} s H d i => H (s.label d i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Stream.view

/--
info: def Cryptix.CertiAkita.LinkCoin.Stream.embed : {k : ℕ} →
  Cryptix.CertiAkita.LinkCoin.Stream k →
    Cryptix.CertiAkita.Qrom.Chain.Address Cryptix.CertiAkita.LinkDigest.Key k ↪ Cryptix.CertiAkita.LinkDigest.Space :=
fun {k} s =>
  {
    toFun := fun x =>
      match x with
      | Sum.inl a => Cryptix.CertiAkita.LinkCoin.parent a
      | Sum.inr ((PUnit.unit, d), i) => s.label d i,
    inj' := Cryptix.CertiAkita.LinkCoin.Stream.embed._proof_1 s }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Stream.embed

/--
info: @Cryptix.CertiAkita.LinkCoin.on_splice : ∀ {k : ℕ} (s : Cryptix.CertiAkita.LinkCoin.Stream k)
  (F : Cryptix.CertiAkita.Qrom.Chain.Oracle Cryptix.CertiAkita.LinkDigest.Key k)
  (G : Cryptix.CertiAkita.LinkCoin.Side s),
  Cryptix.CertiAkita.LinkCoin.On s (Cryptix.CertiAkita.Qrom.Restriction.splice s.embed F G) = F
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.on_splice

/--
info: @Cryptix.CertiAkita.LinkCoin.prior_splice : ∀ {k : ℕ} (s : Cryptix.CertiAkita.LinkCoin.Stream k)
  (F : Cryptix.CertiAkita.Qrom.Chain.Oracle Cryptix.CertiAkita.LinkDigest.Key k)
  (G : Cryptix.CertiAkita.LinkCoin.Side s),
  Cryptix.CertiAkita.LinkCoin.prior s (Cryptix.CertiAkita.Qrom.Restriction.splice s.embed F G) = G
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.prior_splice

/--
info: @Cryptix.CertiAkita.LinkCoin.view_splice : ∀ {k : ℕ} (s : Cryptix.CertiAkita.LinkCoin.Stream k)
  (F : Cryptix.CertiAkita.Qrom.Chain.Oracle Cryptix.CertiAkita.LinkDigest.Key k)
  (G : Cryptix.CertiAkita.LinkCoin.Side s) (d : Cryptix.CertiBlake2b.Digest64),
  s.view (Cryptix.CertiAkita.Qrom.Restriction.splice s.embed F G) d = fun i => F (Sum.inr (((), d), i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.view_splice

/--
info: @Cryptix.CertiAkita.LinkCoin.hit_splice : ∀ {k : ℕ} (s : Cryptix.CertiAkita.LinkCoin.Stream k)
  (test :
    Cryptix.CertiAkita.LinkCoin.Side s →
      List Cryptix.CertiAkita.LinkDigest.Key → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  (fs : Cryptix.CertiAkita.Qrom.Chain.Steps Cryptix.CertiAkita.LinkDigest.Key) (start : Cryptix.CertiBlake2b.Digest64)
  (F : Cryptix.CertiAkita.Qrom.Chain.Oracle Cryptix.CertiAkita.LinkDigest.Key k)
  (G : Cryptix.CertiAkita.LinkCoin.Side s),
  Cryptix.CertiAkita.LinkCoin.Hit s test fs start (Cryptix.CertiAkita.Qrom.Restriction.splice s.embed F G) ↔
    have p := Cryptix.CertiAkita.Qrom.Chain.book F fs [] start;
    test G p.1 fun i => F (Sum.inr (((), p.2), i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.hit_splice

/--
info: @Cryptix.CertiAkita.LinkCoin.hit_bound : ∀ {k : ℕ} (s : Cryptix.CertiAkita.LinkCoin.Stream k) {W : Type}
  [inst : Fintype W]
  (test :
    Cryptix.CertiAkita.LinkCoin.Side s →
      List Cryptix.CertiAkita.LinkDigest.Key → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  (n : ℕ) (fs : W → Cryptix.CertiAkita.Qrom.Chain.Steps Cryptix.CertiAkita.LinkDigest.Key)
  (start : W → Cryptix.CertiBlake2b.Digest64)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  {ε : ℝ},
  0 ≤ ε →
    (∀ (G : Cryptix.CertiAkita.LinkCoin.Side s) (ms : List Cryptix.CertiAkita.LinkDigest.Key),
        ms.length = n → Cryptix.CertiFRI.Oracle.FractionLE (test G ms) ε) →
      (∀ (w : W), Cryptix.CertiAkita.Qrom.Chain.copied Cryptix.CertiAkita.LinkDigest.Key.prev (fs w)) →
        (∀ (w : W), List.length (fs w) = n) →
          (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
              Cryptix.CertiAkita.LinkCoin.Hit s test (fs w) (start w) H) ≤
            Cryptix.CertiAkita.Qrom.Chain.price Q (n + 1) ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.hit_bound

/--
info: Cryptix.CertiAkita.LinkCoin.session_code : ∀ (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.LinkCoin.sessionPlace r d) = 270
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.session_code

/--
info: @Cryptix.CertiAkita.LinkCoin.session_inj : ∀ {r d r' d' : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.LinkCoin.sessionPlace r d = Cryptix.CertiAkita.LinkCoin.sessionPlace r' d' → r = r' ∧ d = d'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.session_inj

/--
info: Cryptix.CertiAkita.LinkCoin.gold_blake : ∀ (seed : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.LinkCoin.MatchesGold
    (Cryptix.CertiAkita.LinkCoin.goldStream.view Cryptix.CertiAkita.LinkDigest.blake
      (Cryptix.CertiAkita.LinkDigest.toDigest seed))
    seed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_blake

/--
info: Cryptix.CertiAkita.LinkCoin.post_blake : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (j : Fin 3),
  Cryptix.CertiAkita.LinkCoin.post
      (Cryptix.CertiAkita.LinkCoin.postStream.view Cryptix.CertiAkita.LinkDigest.blake
        (Cryptix.CertiAkita.LinkDigest.toDigest d))
      j =
    Cryptix.CertiAkita.LinkWire.draw? d ↑j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.post_blake

/--
info: Cryptix.CertiAkita.LinkCoin.session_blake : ∀ (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (Cryptix.CertiAkita.LinkDigest.blake (Cryptix.CertiAkita.LinkCoin.sessionPlace r d)) =
    Cryptix.CertiAkita.LinkWire.sessionHash r d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.session_blake

/--
info: Cryptix.CertiAkita.LinkCoin.fields_blake : Cryptix.CertiAkita.LinkCoin.fields Cryptix.CertiAkita.LinkDigest.blake =
  Cryptix.CertiAkita.LinkGame.nativeFields
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.fields_blake

/--
info: @Cryptix.CertiAkita.LinkCoin.field_gold : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) nv ctx root air wire t
      (Cryptix.CertiAkita.LinkCoin.fields H) →
    Cryptix.CertiAkita.LinkCoin.golds
        (Cryptix.CertiAkita.LinkCoin.goldStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest t.seed)) =
      some t.gold
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.field_gold

/--
info: Cryptix.CertiAkita.LinkCoin.field_draw : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64)
  (i : Fin 3),
  (Cryptix.CertiAkita.LinkCoin.fields H).draw d ↑i =
    Cryptix.CertiAkita.LinkCoin.post
      (Cryptix.CertiAkita.LinkCoin.postStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest d)) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.field_draw

/--
info: @Cryptix.CertiAkita.LinkCoin.first_bound : ∀ {k : ℕ} {W : Type} [inst : Fintype W]
  (s : Cryptix.CertiAkita.LinkCoin.Stream k)
  (test : Cryptix.CertiAkita.LinkDigest.Seed → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  (pick : W → Cryptix.CertiAkita.LinkPath.Input)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  {ε : ℝ},
  0 ≤ ε →
    (∀ (a : Cryptix.CertiAkita.LinkDigest.Seed), Cryptix.CertiFRI.Oracle.FractionLE (test a) ε) →
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          test (pick w).seed (s.view H (Cryptix.CertiAkita.LinkCoin.d0 H (pick w)))) ≤
        Cryptix.CertiAkita.Qrom.Chain.price Q 2 ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.first_bound

/--
info: @Cryptix.CertiAkita.LinkCoin.second_bound : ∀ {k : ℕ} {W : Type} [inst : Fintype W]
  (s : Cryptix.CertiAkita.LinkCoin.Stream k)
  (test :
    Cryptix.CertiAkita.LinkCoin.Side s →
      Cryptix.CertiAkita.LinkDigest.Seed →
        Cryptix.CertiAkita.LinkDigest.Bind → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  (pick : W → Cryptix.CertiAkita.LinkPath.Input)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  {ε : ℝ},
  0 ≤ ε →
    (∀ (G : Cryptix.CertiAkita.LinkCoin.Side s) (a : Cryptix.CertiAkita.LinkDigest.Seed)
        (b : Cryptix.CertiAkita.LinkDigest.Bind), Cryptix.CertiFRI.Oracle.FractionLE (test G a b) ε) →
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          test (Cryptix.CertiAkita.LinkCoin.prior s H) (pick w).seed (Cryptix.CertiAkita.LinkCoin.boundKey H (pick w))
            (s.view H (Cryptix.CertiAkita.LinkCoin.d1 H (pick w)))) ≤
        Cryptix.CertiAkita.Qrom.Chain.price Q 3 ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.second_bound

/--
info: Cryptix.CertiAkita.LinkCoin.off_gold : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 80),
  Cryptix.CertiAkita.LinkCoin.goldPlace d i ∉ Set.range ⇑Cryptix.CertiAkita.LinkDigest.place
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.off_gold

/--
info: Cryptix.CertiAkita.LinkCoin.off_sign : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 262144),
  Cryptix.CertiAkita.LinkCoin.signPlace d i ∉ Set.range ⇑Cryptix.CertiAkita.LinkDigest.place
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.off_sign

/--
info: Cryptix.CertiAkita.LinkCoin.off_post : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 48),
  Cryptix.CertiAkita.LinkCoin.postPlace d i ∉ Set.range ⇑Cryptix.CertiAkita.LinkDigest.place
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.off_post

/--
info: Cryptix.CertiAkita.LinkCoin.off_session : ∀ (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.LinkCoin.sessionPlace r d ∉ Set.range ⇑Cryptix.CertiAkita.LinkDigest.place
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.off_session

/--
info: Cryptix.CertiAkita.LinkCoin.gold_off_post : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 80),
  Cryptix.CertiAkita.LinkCoin.goldPlace d i ∉ Set.range ⇑Cryptix.CertiAkita.LinkCoin.postStream.embed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_off_post

/--
info: Cryptix.CertiAkita.LinkCoin.sign_off_post : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 262144),
  Cryptix.CertiAkita.LinkCoin.signPlace d i ∉ Set.range ⇑Cryptix.CertiAkita.LinkCoin.postStream.embed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sign_off_post

/--
info: @Cryptix.CertiAkita.LinkCoin.view_fixed : ∀ {D : Type} (e : D ↪ Cryptix.CertiAkita.LinkDigest.Space)
  (H : Cryptix.CertiAkita.LinkPath.Hash) {k : ℕ} (s : Cryptix.CertiAkita.LinkCoin.Stream k),
  (∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin (k + 1)), s.label d i ∉ Set.range ⇑e) →
    s.view (Cryptix.CertiAkita.LinkCoin.fill e fun z => H ↑z) = s.view H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.view_fixed

/--
info: Cryptix.CertiAkita.LinkCoin.fields_fixed : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.LinkCoin.fields
      (Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.LinkDigest.place
        (Cryptix.CertiAkita.LinkPath.outside Cryptix.CertiAkita.LinkDigest.place H)) =
    Cryptix.CertiAkita.LinkCoin.fields H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.fields_fixed

/--
info: Cryptix.CertiAkita.LinkCoin.counter_size : ∀ (d : Cryptix.CertiBlake2b.Digest64) (j i : ℕ),
  (Cryptix.CertiAkita.LinkCoin.counter d j i).size = 96
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.counter_size

/--
info: @Cryptix.CertiAkita.LinkCoin.counter_inj : ∀ {d e : Cryptix.CertiBlake2b.Digest64} {j k : Fin 32} {i r : Fin 16},
  Cryptix.CertiAkita.LinkCoin.counter d ↑j ↑i = Cryptix.CertiAkita.LinkCoin.counter e ↑k ↑r → d = e ∧ j = k ∧ i = r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.counter_inj

/--
info: Cryptix.CertiAkita.LinkCoin.gold_index : ∀ (d : Cryptix.CertiBlake2b.Digest64) (j : Fin 5) (i : Fin 16),
  (Cryptix.CertiAkita.LinkCoin.goldPlace d (Cryptix.CertiAkita.LinkCoin.goldIndex j i)).label =
    ("IX.Akita.LGold01".toUTF8, Cryptix.CertiAkita.LinkCoin.counter d ↑j ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_index

/--
info: Cryptix.CertiAkita.LinkCoin.post_index : ∀ (d : Cryptix.CertiBlake2b.Digest64) (j : Fin 3) (i : Fin 16),
  (Cryptix.CertiAkita.LinkCoin.postPlace d (Cryptix.CertiAkita.LinkCoin.postIndex j i)).label =
    ("IX.Akita.LDraw01".toUTF8, Cryptix.CertiAkita.LinkCoin.counter d ↑j ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.post_index

/--
info: Cryptix.CertiAkita.LinkCoin.address_message : ∀ (tag : String) (len : tag.toUTF8.size = 16)
  (d : Cryptix.CertiBlake2b.Digest64) (i : ℕ),
  (Cryptix.CertiAkita.LinkCoin.address tag len d i).message = Cryptix.CertiAkita.LinkCoin.counter d (i / 16) (i % 16)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.address_message

/--
info: @Cryptix.CertiAkita.LinkCoin.gold_inj : ∀ {i j : Fin 80} {d e : Cryptix.CertiBlake2b.Digest64},
  Cryptix.CertiAkita.LinkCoin.goldPlace d i = Cryptix.CertiAkita.LinkCoin.goldPlace e j → d = e ∧ i = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_inj

/--
info: @Cryptix.CertiAkita.LinkCoin.post_inj : ∀ {i j : Fin 48} {d e : Cryptix.CertiBlake2b.Digest64},
  Cryptix.CertiAkita.LinkCoin.postPlace d i = Cryptix.CertiAkita.LinkCoin.postPlace e j → d = e ∧ i = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.post_inj

/--
info: Cryptix.CertiAkita.LinkCoin.post_ne_draw : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 48)
  (e : Cryptix.CertiBlake2b.Digest64) (r : Fin 16),
  Cryptix.CertiAkita.LinkCoin.postPlace d i ≠ Cryptix.CertiAkita.LinkDigest.place (Sum.inr (((), e), r))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.post_ne_draw

/--
info: Cryptix.CertiAkita.LinkCoin.parent_code : ∀ (k : Cryptix.CertiAkita.LinkDigest.Key),
  Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.LinkCoin.parent k) = 267 ∨
    Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.LinkCoin.parent k) = 243 ∨
      Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.LinkCoin.parent k) = 282
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.parent_code

/--
info: Cryptix.CertiAkita.LinkCoin.draw_code : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 16),
  Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.LinkDigest.place (Sum.inr (((), d), i))) = 250
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.draw_code

/--
info: Cryptix.CertiAkita.LinkCoin.gold_code : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 80),
  Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.LinkCoin.goldPlace d i) = 253
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_code

/--
info: Cryptix.CertiAkita.LinkCoin.post_code : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 48),
  Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.LinkCoin.postPlace d i) = 250
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.post_code

/--
info: 'Cryptix.CertiAkita.LinkCoin.on_splice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.on_splice

/--
info: 'Cryptix.CertiAkita.LinkCoin.prior_splice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.prior_splice

/--
info: 'Cryptix.CertiAkita.LinkCoin.view_splice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.view_splice

/--
info: 'Cryptix.CertiAkita.LinkCoin.hit_splice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.hit_splice

/--
info: 'Cryptix.CertiAkita.LinkCoin.hit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.hit_bound

/--
info: 'Cryptix.CertiAkita.LinkCoin.session_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.session_code

/--
info: 'Cryptix.CertiAkita.LinkCoin.session_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.session_inj

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_blake

/--
info: 'Cryptix.CertiAkita.LinkCoin.post_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.post_blake

/--
info: 'Cryptix.CertiAkita.LinkCoin.session_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.session_blake

/--
info: 'Cryptix.CertiAkita.LinkCoin.fields_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.fields_blake

/--
info: 'Cryptix.CertiAkita.LinkCoin.field_gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.field_gold

/--
info: 'Cryptix.CertiAkita.LinkCoin.field_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.field_draw

/--
info: 'Cryptix.CertiAkita.LinkCoin.first_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.first_bound

/--
info: 'Cryptix.CertiAkita.LinkCoin.second_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.second_bound

/--
info: 'Cryptix.CertiAkita.LinkCoin.off_gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.off_gold

/--
info: 'Cryptix.CertiAkita.LinkCoin.off_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.off_sign

/--
info: 'Cryptix.CertiAkita.LinkCoin.off_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.off_post

/--
info: 'Cryptix.CertiAkita.LinkCoin.off_session' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.off_session

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_off_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_off_post

/--
info: 'Cryptix.CertiAkita.LinkCoin.sign_off_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sign_off_post

/--
info: 'Cryptix.CertiAkita.LinkCoin.view_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.view_fixed

/--
info: 'Cryptix.CertiAkita.LinkCoin.fields_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.fields_fixed

/--
info: 'Cryptix.CertiAkita.LinkCoin.counter_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.counter_size

/--
info: 'Cryptix.CertiAkita.LinkCoin.counter_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.counter_inj

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_index

/--
info: 'Cryptix.CertiAkita.LinkCoin.post_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.post_index

/--
info: 'Cryptix.CertiAkita.LinkCoin.address_message' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.address_message

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_inj

/--
info: 'Cryptix.CertiAkita.LinkCoin.post_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.post_inj

/--
info: 'Cryptix.CertiAkita.LinkCoin.post_ne_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.post_ne_draw

/--
info: 'Cryptix.CertiAkita.LinkCoin.parent_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.parent_code

/--
info: 'Cryptix.CertiAkita.LinkCoin.draw_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.draw_code

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_code

/--
info: 'Cryptix.CertiAkita.LinkCoin.post_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.post_code
