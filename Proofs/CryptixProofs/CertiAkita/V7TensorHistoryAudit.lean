import CryptixProofs.CertiAkita.V7TensorHistory

/-! Tensor input recovery, counter readout and agreement before the vector draw. -/

set_option pp.proofs true
open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiAkita.V7.Recovery.Wide

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.narrow : (sys : System5) →
  (extra : ℕ) →
    Side sys extra → Active sys extra → Qrom.Restriction.Extra (PrefixChain.embed sys extra 6) → WireHash.Reply :=
fun sys extra G F => Qrom.Restriction.outside (PrefixChain.embed sys extra 6) (world sys extra G F)
-/
#guard_msgs (whitespace := lax) in
#print narrow

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.lanes : (sys : System5) →
  (extra : ℕ) → Active sys extra → PrefixChain.Active sys extra :=
fun sys extra F x =>
  match x with
  | Sum.inl m => F (Sum.inl m)
  | Sum.inr (p, i) => F (Sum.inr (p, Fin.castLE lanes._proof_1 i))
-/
#guard_msgs (whitespace := lax) in
#print lanes

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.priorSide : (sys : System5) →
  (extra : ℕ) → Side sys extra → Qrom.Restriction.Extra (PrefixChain.embed sys extra 6) → WireHash.Reply :=
fun sys extra G => narrow sys extra G fun x => Cryptix.CertiBlake2b.Digest64.zero
-/
#guard_msgs (whitespace := lax) in
#print priorSide

/--
info: structure Cryptix.CertiAkita.V7.Recovery.Wide.Witness (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
  (outside : WireHash.Table) (G : Side sys extra) : Type
number of parameters: 6
fields:
  Cryptix.CertiAkita.V7.Recovery.Wide.Witness.F : Active sys extra
  Cryptix.CertiAkita.V7.Recovery.Wide.Witness.a : Sponge.Attempt
  Cryptix.CertiAkita.V7.Recovery.Wide.Witness.hdr : DrawPins.Header
  Cryptix.CertiAkita.V7.Recovery.Wide.Witness.π : DrawPins.Shard
  Cryptix.CertiAkita.V7.Recovery.Wide.Witness.conditions : Recovery.Conditions sys extra b
  Cryptix.CertiAkita.V7.Recovery.Wide.Witness.accepted : PrefixPrice.accepted sys extra b vk outside self.a
      (world sys extra G self.F)
  Cryptix.CertiAkita.V7.Recovery.Wide.Witness.hh : self.a.batch.preamble.headers[0]? = some self.hdr
  Cryptix.CertiAkita.V7.Recovery.Wide.Witness.hp : self.a.batch.proofs[0]? = some self.π
constructor:
  Cryptix.CertiAkita.V7.Recovery.Wide.Witness.mk {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
    {outside : WireHash.Table} {G : Side sys extra} (F : Active sys extra) (a : Sponge.Attempt) (hdr : DrawPins.Header)
    (π : DrawPins.Shard) (conditions : Recovery.Conditions sys extra b)
    (accepted : PrefixPrice.accepted sys extra b vk outside a (world sys extra G F))
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π) : Witness sys extra b vk outside G
-/
#guard_msgs (whitespace := lax) in
#print Witness

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.witness : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} →
            Recovery.Conditions sys extra b →
              {F : Active sys extra} →
                {a : Sponge.Attempt} →
                  {hdr : DrawPins.Header} →
                    {π : DrawPins.Shard} →
                      PrefixPrice.accepted sys extra b vk outside a (world sys extra G F) →
                        a.batch.preamble.headers[0]? = some hdr →
                          a.batch.proofs[0]? = some π → Witness sys extra b vk outside G :=
fun {sys} {extra} {b} {vk} {outside} {G} c {F} {a} {hdr} {π} ok hh hp =>
  { F := F, a := a, hdr := hdr, π := π, conditions := c, accepted := ok, hh := hh, hp := hp }
-/
#guard_msgs (whitespace := lax) in
#print witness

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.full : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} → Witness sys extra b vk outside G → WireHash.Right sys extra → WireHash.Reply :=
fun {sys} {extra} {b} {vk} {outside} {G} u => world sys extra G u.F
-/
#guard_msgs (whitespace := lax) in
#print Witness.full

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.H : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} → Witness sys extra b vk outside G → WireHash.Label → WireHash.Reply :=
fun {sys} {extra} {b} {vk} {outside} {G} u => PrefixPrice.physical sys extra outside u.full
-/
#guard_msgs (whitespace := lax) in
#print Witness.H

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.T : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} →
            Witness sys extra b vk outside G → Physical.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun {sys} {extra} {b} {vk} {outside} {G} u => transcript sys extra outside G u.F
-/
#guard_msgs (whitespace := lax) in
#print Witness.T

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.com : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} → Witness sys extra b vk outside G → PrefixPrice.Interpret → DrawPins.Rows :=
fun {sys} {extra} {b} {vk} {outside} {G} u policy => PrefixPrice.rows sys extra outside policy u.a u.full
-/
#guard_msgs (whitespace := lax) in
#print Witness.com

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.f : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} → {G : Side sys extra} → Witness sys extra b vk outside G → PcsStep.Frame :=
fun {sys} {extra} {b} {vk} {outside} {G} u => PcsStep.frame (Profile.capped sys) vk u.a u.H 0 u.π
-/
#guard_msgs (whitespace := lax) in
#print Witness.f

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.side : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} →
            Witness sys extra b vk outside G →
              Qrom.Restriction.Extra (PrefixChain.embed sys extra 6) → WireHash.Reply :=
fun {sys} {extra} {b} {vk} {outside} {G} u => narrow sys extra G u.F
-/
#guard_msgs (whitespace := lax) in
#print Witness.side

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.short : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} → Witness sys extra b vk outside G → PrefixChain.Active sys extra :=
fun {sys} {extra} {b} {vk} {outside} {G} u => lanes sys extra u.F
-/
#guard_msgs (whitespace := lax) in
#print Witness.short

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.x5 : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} → Witness sys extra b vk outside G → PrefixChain.Parent sys extra :=
fun {sys} {extra} {b} {vk} {outside} {G} u =>
  PrefixChain.fifth sys extra u.a (u.F (Sum.inl (PrefixChain.x₄ sys extra vk outside u.a 6 u.side u.short)))
-/
#guard_msgs (whitespace := lax) in
#print Witness.x5

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.x6 : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} → Witness sys extra b vk outside G → PrefixChain.Parent sys extra :=
fun {sys} {extra} {b} {vk} {outside} {G} u => Recovery.sixth sys extra u.a u.π (u.F (Sum.inl u.x5))
-/
#guard_msgs (whitespace := lax) in
#print Witness.x6

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.log : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} → Witness sys extra b vk outside G → List (PrefixChain.Parent sys extra) :=
fun {sys} {extra} {b} {vk} {outside} {G} u =>
  [u.x6, u.x5, PrefixChain.x₄ sys extra vk outside u.a 6 u.side u.short,
    PrefixChain.x₃ sys extra vk outside u.a 6 u.side u.short, PrefixChain.x₂ sys extra vk u.a 6 u.side u.short,
    PrefixChain.x₁ sys extra vk u.a 6 u.side]
-/
#guard_msgs (whitespace := lax) in
#print Witness.log

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.d5 : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} → Witness sys extra b vk outside G → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun {sys} {extra} {b} {vk} {outside} {G} u => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (u.F (Sum.inl u.x5))
-/
#guard_msgs (whitespace := lax) in
#print Witness.d5

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.d6 : {sys : System5} →
  {extra : ℕ} →
    {b : BatchBounds} →
      {vk : Digest64} →
        {outside : WireHash.Table} →
          {G : Side sys extra} → Witness sys extra b vk outside G → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun {sys} {extra} {b} {vk} {outside} {G} u => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (u.F (Sum.inl u.x6))
-/
#guard_msgs (whitespace := lax) in
#print Witness.d6

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.steps : (sys : System5) →
  (extra : ℕ) →
    Digest64 →
      WireHash.Table →
        Side sys extra → Sponge.Attempt → DrawPins.Shard → Qrom.Chain.Steps (PrefixChain.Parent sys extra) :=
fun sys extra vk outside G a π =>
  [PrefixChain.first sys extra vk a, PrefixChain.second sys extra a,
    PrefixChain.third sys extra outside 6 (priorSide sys extra G),
    PrefixChain.fourth sys extra outside a 6 (priorSide sys extra G), PrefixChain.fifth sys extra a,
    Recovery.sixth sys extra a π]
-/
#guard_msgs (whitespace := lax) in
#print steps

/--
info: split : ∀ (sys : System5) (extra : ℕ) (G : Side sys extra) (F : Active sys extra),
  PrefixChain.world sys extra 6 (narrow sys extra G F) (lanes sys extra F) = world sys extra G F
-/
#guard_msgs (whitespace := lax) in
#check @split

/--
info: side_seed : ∀ (sys : System5) (extra : ℕ) (G : Side sys extra) (F : Active sys extra),
  narrow sys extra G F (PrefixChain.seed sys extra 6) = G (seed sys extra)
-/
#guard_msgs (whitespace := lax) in
#check @side_seed

/--
info: transcript_eq : ∀ (sys : System5) (extra : ℕ) (G : Side sys extra) (F : Active sys extra) (outside : WireHash.Table),
  PrefixChain.transcript sys extra 6 outside (narrow sys extra G F) (lanes sys extra F) =
    transcript sys extra outside G F
-/
#guard_msgs (whitespace := lax) in
#check @transcript_eq

/--
info: side_prior : ∀ (sys : System5) (extra : ℕ) (G : Side sys extra) (F : Active sys extra) (outside : WireHash.Table)
  {t : UInt64},
  t ≠ 6 →
    ∀ (d : WireHash.Reply),
      PrefixChain.prior sys extra outside 6 (narrow sys extra G F) t d =
        OpeningDraw.read
          (LookupDraw.streamAt (frozen sys extra outside G) t (Cryptix.CertiBlake2b.P3Bridge.toP3Digest d))
-/
#guard_msgs (whitespace := lax) in
#check @side_prior

/--
info: prior_eq : ∀ (sys : System5) (extra : ℕ) (G : Side sys extra) (F : Active sys extra) (outside : WireHash.Table)
  {t : UInt64},
  t ≠ 6 →
    PrefixChain.prior sys extra outside 6 (narrow sys extra G F) t =
      PrefixChain.prior sys extra outside 6 (priorSide sys extra G) t
-/
#guard_msgs (whitespace := lax) in
#check @prior_eq

/--
info: third_eq : ∀ (sys : System5) (extra : ℕ) (G : Side sys extra) (F : Active sys extra) (outside : WireHash.Table),
  PrefixChain.third sys extra outside 6 (narrow sys extra G F) =
    PrefixChain.third sys extra outside 6 (priorSide sys extra G)
-/
#guard_msgs (whitespace := lax) in
#check @third_eq

/--
info: fourth_eq : ∀ (sys : System5) (extra : ℕ) (G : Side sys extra) (F : Active sys extra) (outside : WireHash.Table)
  (a : Sponge.Attempt),
  PrefixChain.fourth sys extra outside a 6 (narrow sys extra G F) =
    PrefixChain.fourth sys extra outside a 6 (priorSide sys extra G)
-/
#guard_msgs (whitespace := lax) in
#check @fourth_eq

/--
info: decode_eq : ∀ (sys : System5) (extra : ℕ) (G : Side sys extra) (F : Active sys extra) (outside : WireHash.Table)
  (vk : Digest64),
  PrefixChain.decode sys extra vk outside 6 (narrow sys extra G F) =
    PrefixChain.decode sys extra vk outside 6 (priorSide sys extra G)
-/
#guard_msgs (whitespace := lax) in
#check @decode_eq

/--
info: @Witness.yes : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G), WireHash.execute (Profile.capped sys) vk u.a u.H = true
-/
#guard_msgs (whitespace := lax) in
#check @Witness.yes

/--
info: @Witness.safe : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G), ¬Physical.Aborted u.T
-/
#guard_msgs (whitespace := lax) in
#check @Witness.safe

/--
info: @Witness.shape : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G), u.f.Shape
-/
#guard_msgs (whitespace := lax) in
#check @Witness.shape

/--
info: @Witness.layout : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G), RecoverLayout.Bounds u.f (Profile.capped sys)
-/
#guard_msgs (whitespace := lax) in
#check @Witness.layout

/--
info: @Witness.loaded : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G),
  PrefixChain.Loaded sys extra vk outside u.a b (PrefixChain.world sys extra 6 u.side u.short) u.hdr u.π
-/
#guard_msgs (whitespace := lax) in
#check @Witness.loaded

/--
info: @Witness.value_bytes : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G),
  Recovery.valueMsg sys u.a u.π = RecoverTensor.valuesBytes u.f.values
-/
#guard_msgs (whitespace := lax) in
#check @Witness.value_bytes

/--
info: @Witness.value_fits : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G),
  (Recovery.valueMsg sys u.a u.π).size ≤ WireHash.span sys extra - 72
-/
#guard_msgs (whitespace := lax) in
#check @Witness.value_fits

/--
info: steps_length : ∀ (sys : System5) (extra : ℕ) (vk : Digest64) (outside : WireHash.Table) (G : Side sys extra)
  (a : Sponge.Attempt) (π : DrawPins.Shard), List.length (steps sys extra vk outside G a π) = 6
-/
#guard_msgs (whitespace := lax) in
#check @steps_length

/--
info: copies : ∀ (sys : System5) (extra : ℕ) (vk : Digest64) (outside : WireHash.Table) (G : Side sys extra)
  (a : Sponge.Attempt) (π : DrawPins.Shard),
  Qrom.Chain.copied (PrefixChain.prev sys extra) (steps sys extra vk outside G a π)
-/
#guard_msgs (whitespace := lax) in
#check @copies

/--
info: @Witness.recorded : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G),
  Qrom.Chain.book u.F (steps sys extra vk outside G u.a u.π) [] (G (seed sys extra)) = (u.log, u.F (Sum.inl u.x6))
-/
#guard_msgs (whitespace := lax) in
#check @Witness.recorded

/--
info: @Witness.fifth : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G),
  PrefixChain.parent sys extra u.x5 = MainDraw.zetaKey u.T (Profile.capped sys) vk u.a 0 u.π
-/
#guard_msgs (whitespace := lax) in
#check @Witness.fifth

/--
info: @Witness.fifth_digest : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G),
  u.T (MainDraw.zetaKey u.T (Profile.capped sys) vk u.a 0 u.π) = u.d5
-/
#guard_msgs (whitespace := lax) in
#check @Witness.fifth_digest

/--
info: @Witness.at_five : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G), LookupDraw.Phase u.T u.f.state 5 u.d5 ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Witness.at_five

/--
info: @Witness.sixth_key : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G),
  PrefixChain.parent sys extra u.x6 = RecoverTensor.key u.f u.d5
-/
#guard_msgs (whitespace := lax) in
#check @Witness.sixth_key

/--
info: @Witness.sixth_digest : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G), u.T (RecoverTensor.key u.f u.d5) = u.d6
-/
#guard_msgs (whitespace := lax) in
#check @Witness.sixth_digest

/--
info: @Witness.equalT : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G), RecoverTensor.T u.f = u.T
-/
#guard_msgs (whitespace := lax) in
#check @Witness.equalT

/--
info: @Witness.row_eq : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G),
  RecoverTensor.first1280 (RecoverTensor.stream u.f u.d5) = fun i => u.F (Sum.inr (((), u.F (Sum.inl u.x6)), i))
-/
#guard_msgs (whitespace := lax) in
#check @Witness.row_eq

/--
info: @Witness.zeta : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G),
  PrefixChain.prior sys extra outside 6 (priorSide sys extra G) 5 (PrefixChain.prev sys extra u.x6) =
    some (DrawPins.main (Profile.capped sys) vk u.a u.H 0 u.π).zeta.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Witness.zeta

/--
info: @Witness.info : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u : Witness sys extra b vk outside G),
  PrefixChain.decode sys extra vk outside 6 (priorSide sys extra G) (PrefixChain.x₁ sys extra vk u.a 6 u.side)
      (PrefixChain.x₂ sys extra vk u.a 6 u.side u.short) (PrefixChain.x₃ sys extra vk outside u.a 6 u.side u.short)
      (PrefixChain.x₄ sys extra vk outside u.a 6 u.side u.short) =
    some (PrefixChain.info sys extra vk outside u.a u.full u.hdr u.π)
-/
#guard_msgs (whitespace := lax) in
#check @Witness.info

/--
info: @Witness.rows_eq : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u v : Witness sys extra b vk outside G) (policy : PrefixPrice.Interpret),
  u.a.batch.preamble = v.a.batch.preamble → u.com policy = v.com policy
-/
#guard_msgs (whitespace := lax) in
#check @Witness.rows_eq

/--
info: @Witness.unique : ∀ {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64} {outside : WireHash.Table}
  {G : Side sys extra} (u v : Witness sys extra b vk outside G) (policy : PrefixPrice.Interpret),
  u.log = v.log →
    u.f.shape = v.f.shape ∧ (Recovery.view u.f).raw 0 = (Recovery.view v.f).raw 0 ∧ u.com policy = v.com policy
-/
#guard_msgs (whitespace := lax) in
#check @Witness.unique

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms split

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.side_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms side_seed

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.transcript_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transcript_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.side_prior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms side_prior

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.prior_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prior_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.third_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms third_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.fourth_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourth_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.decode_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decode_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.yes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.yes

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.safe

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.shape

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.layout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.layout

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.loaded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.loaded

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.value_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.value_bytes

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.value_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.value_fits

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.steps_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms steps_length

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.copies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms copies

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.recorded

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.fifth

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.fifth_digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.fifth_digest

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.at_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.at_five

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.sixth_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.sixth_key

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.sixth_digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.sixth_digest

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.equalT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.equalT

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.row_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.row_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.zeta

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.info

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.rows_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.rows_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.unique
