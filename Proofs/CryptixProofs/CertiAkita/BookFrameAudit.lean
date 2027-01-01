import CryptixProofs.CertiAkita.BookComplete

/-! Canonical opening through all nonterminal cursor transitions. -/

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.Book.Residual : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Residual.equation : Cryptix.CertiAkita.Book.Equation
  Cryptix.CertiAkita.Book.Residual.challenges : Array Cryptix.CertiAkita.BookSparse.Challenge
constructor:
  Cryptix.CertiAkita.Book.Residual.mk (equation : Cryptix.CertiAkita.Book.Equation)
    (challenges : Array Cryptix.CertiAkita.BookSparse.Challenge) : Cryptix.CertiAkita.Book.Residual
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Residual

/--
info: def Cryptix.CertiAkita.Book.resolve? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation → Option Cryptix.CertiAkita.Book.Residual :=
fun p e => do
  let cs ← Cryptix.CertiAkita.BookSparse.decodeLevel? p.nv e.index e.stage.prepared.tape
  pure { equation := e, challenges := cs }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.resolve?

/--
info: def Cryptix.CertiAkita.Book.resolveAll? : Cryptix.CertiAkita.BookWire.Profile →
  List Cryptix.CertiAkita.Book.Equation → Option (List Cryptix.CertiAkita.Book.Residual) :=
fun p x => List.brecOn x (Cryptix.CertiAkita.Book.resolveAll?._f p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.resolveAll?

/--
info: structure Cryptix.CertiAkita.Book.Checked : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Checked.transcript : Cryptix.CertiAkita.Book.Obligations
  Cryptix.CertiAkita.Book.Checked.pending : List Cryptix.CertiAkita.Book.Residual
  Cryptix.CertiAkita.Book.Checked.terminal : Array Cryptix.CertiAkita.BookSparse.Challenge
  Cryptix.CertiAkita.Book.Checked.recovered : Cryptix.CertiAkita.BookTerminal.Last
constructor:
  Cryptix.CertiAkita.Book.Checked.mk (transcript : Cryptix.CertiAkita.Book.Obligations)
    (pending : List Cryptix.CertiAkita.Book.Residual) (terminal : Array Cryptix.CertiAkita.BookSparse.Challenge)
    (recovered : Cryptix.CertiAkita.BookTerminal.Last) : Cryptix.CertiAkita.Book.Checked
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Checked

/--
info: def Cryptix.CertiAkita.Book.checkpoint? : Cryptix.CertiAkita.WideAir.Frame → Option Cryptix.CertiAkita.Book.Checked :=
fun pcs => do
  let o ← Cryptix.CertiAkita.Book.replay? pcs
  let pending ← Cryptix.CertiAkita.Book.resolveAll? o.profile o.equations
  let cs ← Cryptix.CertiAkita.BookTerminal.challenges? o.profile o.terminal
  let last ← Cryptix.CertiAkita.BookTerminal.checked? o.terminal cs
  pure { transcript := o, pending := pending, terminal := cs, recovered := last }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.checkpoint?

/--
info: def Cryptix.CertiAkita.Book.jointWith : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    ByteArray →
      ByteArray → ByteArray → Option (Cryptix.CertiAkita.WideAir.Obligations × Cryptix.CertiAkita.Book.Checked) :=
fun H x ctx pcs air => do
  let r ← Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air
  let checked ← Cryptix.CertiAkita.Book.checkpoint? r.pcs
  pure (r, checked)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.jointWith

/--
info: structure Cryptix.CertiAkita.Book.Format : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Format.hWidth : ℕ
  Cryptix.CertiAkita.Book.Format.foldBits : ℕ
  Cryptix.CertiAkita.Book.Format.tapeBytes : ℕ
  Cryptix.CertiAkita.Book.Format.nextWidth : ℕ
  Cryptix.CertiAkita.Book.Format.mixBits : ℕ
  Cryptix.CertiAkita.Book.Format.tau1Bits : ℕ
constructor:
  Cryptix.CertiAkita.Book.Format.mk (hWidth foldBits tapeBytes nextWidth mixBits tau1Bits : ℕ) :
    Cryptix.CertiAkita.Book.Format
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Format

/--
info: def Cryptix.CertiAkita.Book.Format.rowBits : Cryptix.CertiAkita.Book.Format → ℕ :=
fun f => f.tau1Bits + 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Format.rowBits

/--
info: def Cryptix.CertiAkita.Book.formats : Cryptix.CertiAkita.BookWire.Profile → Array Cryptix.CertiAkita.Book.Format :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 =>
    #[{ hWidth := 16, foldBits := 10, tapeBytes := 33024, nextWidth := 16, mixBits := 11, tau1Bits := 3 },
      { hWidth := 16, foldBits := 8, tapeBytes := 3856, nextWidth := 16, mixBits := 10, tau1Bits := 3 },
      { hWidth := 16, foldBits := 6, tapeBytes := 640, nextWidth := 16, mixBits := 7, tau1Bits := 3 },
      { hWidth := 16, foldBits := 5, tapeBytes := 464, nextWidth := 16, mixBits := 7, tau1Bits := 3 },
      { hWidth := 16, foldBits := 4, tapeBytes := 192, nextWidth := 128, mixBits := 7, tau1Bits := 3 },
      { hWidth := 64, foldBits := 4, tapeBytes := 6112, nextWidth := 64, mixBits := 7, tau1Bits := 3 },
      { hWidth := 64, foldBits := 2, tapeBytes := 4864, nextWidth := 1280, mixBits := 7, tau1Bits := 2 }]
  | Cryptix.CertiAkita.BookWire.Profile.nv30 =>
    #[{ hWidth := 16, foldBits := 9, tapeBytes := 16512, nextWidth := 16, mixBits := 11, tau1Bits := 3 },
      { hWidth := 16, foldBits := 8, tapeBytes := 3872, nextWidth := 16, mixBits := 8, tau1Bits := 3 },
      { hWidth := 16, foldBits := 6, tapeBytes := 848, nextWidth := 16, mixBits := 7, tau1Bits := 3 },
      { hWidth := 16, foldBits := 5, tapeBytes := 384, nextWidth := 16, mixBits := 7, tau1Bits := 3 },
      { hWidth := 16, foldBits := 4, tapeBytes := 176, nextWidth := 128, mixBits := 7, tau1Bits := 3 },
      { hWidth := 64, foldBits := 4, tapeBytes := 6112, nextWidth := 64, mixBits := 7, tau1Bits := 3 },
      { hWidth := 64, foldBits := 2, tapeBytes := 4864, nextWidth := 1280, mixBits := 7, tau1Bits := 2 }]
  | Cryptix.CertiAkita.BookWire.Profile.nv28 =>
    #[{ hWidth := 16, foldBits := 9, tapeBytes := 8192, nextWidth := 16, mixBits := 11, tau1Bits := 3 },
      { hWidth := 16, foldBits := 7, tapeBytes := 1888, nextWidth := 16, mixBits := 8, tau1Bits := 3 },
      { hWidth := 16, foldBits := 6, tapeBytes := 544, nextWidth := 64, mixBits := 7, tau1Bits := 3 },
      { hWidth := 64, foldBits := 5, tapeBytes := 9024, nextWidth := 128, mixBits := 7, tau1Bits := 2 },
      { hWidth := 64, foldBits := 4, tapeBytes := 6112, nextWidth := 64, mixBits := 7, tau1Bits := 3 },
      { hWidth := 64, foldBits := 2, tapeBytes := 4864, nextWidth := 1280, mixBits := 7, tau1Bits := 2 }]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.formats

/--
info: def Cryptix.CertiAkita.Book.digest? : Cryptix.CertiAkita.Book.Cursor →
  Option (ByteArray × Cryptix.CertiAkita.Book.Cursor) :=
fun c =>
  match c.frames with
  | f :: fs => do
    guard (decide (f.site = Cryptix.CertiAkita.Fp128.Wire.Site.digest) = true)
    match f.message with
      | Cryptix.CertiAkita.Fp128.Wire.Message.digest bs => do
        guard ((bs.size == 32) = true)
        pure (bs, { state := Cryptix.CertiAkita.BookSponge.absorb c.state bs, frames := fs })
      | x => none
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.digest?

/--
info: def Cryptix.CertiAkita.Book.levelDigest? : Cryptix.CertiAkita.Book.Format →
  Cryptix.CertiAkita.Book.Cursor → Option (Option ByteArray × Cryptix.CertiAkita.Book.Cursor) :=
fun fmt c =>
  if fmt.nextWidth = 1280 then do
    let __x ← Cryptix.CertiAkita.Book.digest? c
    match __x with
      | (d, c) => pure (some d, c)
  else some (none, c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.levelDigest?

/--
info: def Cryptix.CertiAkita.Book.setupLevel? : Cryptix.CertiAkita.Book.Format →
  ℕ → Cryptix.CertiAkita.Book.Cursor → Option (Cryptix.CertiAkita.Book.Setup × Option ByteArray) :=
fun fmt n c => do
  let __x ← Cryptix.CertiAkita.Book.fields? fmt.hWidth c
  match __x with
    | (payload, c) => do
      let __x ← Cryptix.CertiAkita.Book.fold? c
      match __x with
        | (v, c) => do
          let __x ← Cryptix.CertiAkita.Book.challengeTape? fmt.foldBits fmt.tapeBytes c
          match __x with
            | (tape, c) => do
              let __x ← Cryptix.CertiAkita.Book.fields? fmt.nextWidth c
              match __x with
                | (next, c) => do
                  let __x ← Cryptix.CertiAkita.Book.levelDigest? fmt c
                  match __x with
                    | (digest, c) => do
                      let __x ← Cryptix.CertiAkita.Book.scalar? fmt.mixBits c
                      match __x with
                        | (alpha, c) => do
                          let __x ← Cryptix.CertiAkita.Book.draw? 5 n c
                          match __x with
                            | (tau0, c) => do
                              let __x ← Cryptix.CertiAkita.Book.draw? fmt.tau1Bits fmt.rowBits c
                              match __x with
                                | (tau1, c) =>
                                  pure
                                    ({ payload := payload, responseNonce := v, tape := tape, nextWitness := next,
                                        alpha := alpha, tau0 := tau0, tau1 := tau1, remaining := c },
                                      digest)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.setupLevel?

/--
info: def Cryptix.CertiAkita.Book.Rounds.pass : Cryptix.CertiAkita.Book.Rounds → Cryptix.CertiAkita.BookSum.Pass :=
fun r => { bodies := r.bodies, challenges := r.challenges }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Rounds.pass

/--
info: structure Cryptix.CertiAkita.Book.Tree : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Tree.products : Array Cryptix.CertiAkita.BookSum.Product
  Cryptix.CertiAkita.Book.Tree.leaf : Cryptix.CertiAkita.BookSum.Pass
  Cryptix.CertiAkita.Book.Tree.image : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.Tree.direct : Option Cryptix.CertiAkita.BookSum.Direct
constructor:
  Cryptix.CertiAkita.Book.Tree.mk (products : Array Cryptix.CertiAkita.BookSum.Product)
    (leaf : Cryptix.CertiAkita.BookSum.Pass) (image : Cryptix.CertiAkita.Fp128.F)
    (direct : Option Cryptix.CertiAkita.BookSum.Direct) : Cryptix.CertiAkita.Book.Tree
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Tree

/--
info: def Cryptix.CertiAkita.Book.Tree.validate? : Cryptix.CertiAkita.BookWire.Profile →
  ℕ → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Book.Tree → Option Cryptix.CertiAkita.BookSum.Endpoint :=
fun p i tau0 tree => Cryptix.CertiAkita.BookSum.stage1? p.nv i tau0 tree.products tree.leaf tree.image tree.direct
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Tree.validate?

/--
info: def Cryptix.CertiAkita.Book.products? : ℕ →
  List ℕ →
    Cryptix.CertiAkita.Fp128.F →
      ℕ →
        Cryptix.CertiAkita.Book.Cursor →
          Option
            (Array Cryptix.CertiAkita.BookSum.Product × Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Book.Cursor) :=
fun n x x_1 x_2 x_3 =>
  List.brecOn (motive := fun x =>
    Cryptix.CertiAkita.Fp128.F →
      ℕ →
        Cryptix.CertiAkita.Book.Cursor →
          Option
            (Array Cryptix.CertiAkita.BookSum.Product × Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Book.Cursor))
    x (Cryptix.CertiAkita.Book.products?._f n) x_1 x_2 x_3
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.products?

/--
info: def Cryptix.CertiAkita.Book.tree? : Cryptix.CertiAkita.BookSum.Level →
  Cryptix.CertiAkita.Book.Cursor → Option (Cryptix.CertiAkita.Book.Tree × Cryptix.CertiAkita.Book.Cursor) :=
fun level c => do
  let arities ← Cryptix.CertiAkita.BookSum.arities? level.basis
  let __x ← Cryptix.CertiAkita.Book.products? level.rounds arities 0 1 c
  match __x with
    | (products, claim, c) =>
      if level.cap.isSome = true then do
        let __x ← Cryptix.CertiAkita.Book.value? c
        match __x with
          | (square, c) => do
            let __x ← Cryptix.CertiAkita.Book.fields? 0 c
            match __x with
              | (subclaims, c) => do
                let __x ← Cryptix.CertiAkita.Book.scalar? 1 c
                match __x with
                  | (merge, c) => do
                    let r ← Cryptix.CertiAkita.Book.receive? level.rounds 5 3 (claim + merge * square) c
                    let __x ← Cryptix.CertiAkita.Book.fields? 1 r.remaining
                    match __x with
                      | (vs, c) => do
                        let __x ← Cryptix.CertiAkita.Book.value? c
                        match __x with
                          | (image, c) => do
                            let __x ← Cryptix.CertiAkita.Book.scalar? 1 c
                            match __x with
                              | (eta, c) =>
                                pure
                                  ({ products := products, leaf := r.pass, image := image,
                                      direct :=
                                        some
                                          { square := ↑square, subclaims := subclaims, virtuals := vs, merge := merge,
                                            eta := eta } },
                                    c)
      else do
        let r ← Cryptix.CertiAkita.Book.receive? level.rounds 4 3 claim c
        let __x ← Cryptix.CertiAkita.Book.value? r.remaining
        match __x with
          | (image, c) => pure ({ products := products, leaf := r.pass, image := image, direct := none }, c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.tree?

/--
info: structure Cryptix.CertiAkita.Book.First : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.First.prepared : Cryptix.CertiAkita.Book.Setup
  Cryptix.CertiAkita.Book.First.digest : Option ByteArray
  Cryptix.CertiAkita.Book.First.tree : Cryptix.CertiAkita.Book.Tree
  Cryptix.CertiAkita.Book.First.endpoint : Cryptix.CertiAkita.BookSum.Endpoint
  Cryptix.CertiAkita.Book.First.binary : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.First.mix : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.First.remaining : Cryptix.CertiAkita.Book.Cursor
constructor:
  Cryptix.CertiAkita.Book.First.mk (prepared : Cryptix.CertiAkita.Book.Setup) (digest : Option ByteArray)
    (tree : Cryptix.CertiAkita.Book.Tree) (endpoint : Cryptix.CertiAkita.BookSum.Endpoint)
    (binary mix : Cryptix.CertiAkita.Fp128.F) (remaining : Cryptix.CertiAkita.Book.Cursor) :
    Cryptix.CertiAkita.Book.First
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.First

/--
info: def Cryptix.CertiAkita.Book.binary? : Cryptix.CertiAkita.Book.Format →
  Cryptix.CertiAkita.Book.Cursor → Option (Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Book.Cursor) :=
fun fmt c => if fmt.hWidth = 16 then Cryptix.CertiAkita.Book.scalar? 1 c else some (0, c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.binary?

/--
info: def Cryptix.CertiAkita.Book.first? : Cryptix.CertiAkita.BookWire.Profile →
  ℕ → Cryptix.CertiAkita.Book.Cursor → Option Cryptix.CertiAkita.Book.First :=
fun p i c => do
  let fmt ← (Cryptix.CertiAkita.Book.formats p)[i]?
  let level ← (Cryptix.CertiAkita.BookSum.levels p.nv)[i]?
  let __x ← Cryptix.CertiAkita.Book.setupLevel? fmt level.rounds c
  match __x with
    | (s, digest) => do
      let __x ← Cryptix.CertiAkita.Book.tree? level s.remaining
      match __x with
        | (tree, c) => do
          let endpoint ← Cryptix.CertiAkita.Book.Tree.validate? p i s.tau0 tree
          let __x ← Cryptix.CertiAkita.Book.binary? fmt c
          match __x with
            | (binary, c) => do
              let __x ← Cryptix.CertiAkita.Book.scalar? 1 c
              match __x with
                | (mix, c) =>
                  pure
                    { prepared := s, digest := digest, tree := tree, endpoint := endpoint, binary := binary, mix := mix,
                      remaining := c }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.first?

/--
info: structure Cryptix.CertiAkita.Book.Claim : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Claim.cm : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.Claim.point : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.Claim.value : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.Book.Claim.mk (cm point : Array Cryptix.CertiAkita.Fp128.F) (value : Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.Book.Claim
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Claim

/--
info: def Cryptix.CertiAkita.Book.bind : Cryptix.CertiAkita.Book.Cursor →
  Cryptix.CertiAkita.Book.Claim → Cryptix.CertiAkita.Book.Cursor :=
fun c input => c.feed (Cryptix.CertiAkita.Book.encode input.point ++ Cryptix.CertiAkita.Fp128.le 16 ↑input.value)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.bind

/--
info: def Cryptix.CertiAkita.Book.linear : Cryptix.CertiAkita.BookRhs.Claims →
  Cryptix.CertiAkita.Book.First → Cryptix.CertiAkita.Fp128.F :=
fun claims stage => stage.mix * stage.endpoint.image + claims.relation + claims.opening + stage.endpoint.physical.getD 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.linear

/--
info: structure Cryptix.CertiAkita.Book.Equation : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Equation.index : ℕ
  Cryptix.CertiAkita.Book.Equation.input : Cryptix.CertiAkita.Book.Claim
  Cryptix.CertiAkita.Book.Equation.stage : Cryptix.CertiAkita.Book.First
  Cryptix.CertiAkita.Book.Equation.claims : Cryptix.CertiAkita.BookRhs.Claims
  Cryptix.CertiAkita.Book.Equation.body : Cryptix.CertiAkita.BookSum.Pass
  Cryptix.CertiAkita.Book.Equation.target : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.Equation.witness : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.Book.Equation.mk (index : ℕ) (input : Cryptix.CertiAkita.Book.Claim)
    (stage : Cryptix.CertiAkita.Book.First) (claims : Cryptix.CertiAkita.BookRhs.Claims)
    (body : Cryptix.CertiAkita.BookSum.Pass) (target witness : Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.Book.Equation
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Equation

/--
info: def Cryptix.CertiAkita.Book.Equation.next : Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.Book.Claim :=
fun r => { cm := r.stage.prepared.nextWitness, point := r.body.challenges, value := r.witness }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Equation.next

/--
info: def Cryptix.CertiAkita.Book.second? : Cryptix.CertiAkita.BookWire.Profile →
  ℕ →
    Cryptix.CertiAkita.Book.Claim →
      Cryptix.CertiAkita.Book.First → Option (Cryptix.CertiAkita.Book.Equation × Cryptix.CertiAkita.Book.Cursor) :=
fun p i input s => do
  let l ← (Cryptix.CertiAkita.BookSum.levels p.nv)[i]?
  let claims ←
    Cryptix.CertiAkita.BookRhs.level? p i input.cm s.prepared.payload input.value s.prepared.alpha s.prepared.tau1
  have initial : Cryptix.CertiAkita.Fp128.F := Cryptix.CertiAkita.Book.linear claims s
  let rs ← Cryptix.CertiAkita.Book.receive? l.rounds 3 2 initial s.remaining
  let target ← Cryptix.CertiAkita.BookSum.replay? l.rounds 3 initial none rs.bodies rs.challenges
  let __x ← Cryptix.CertiAkita.Book.value? rs.remaining
  match __x with
    | (v, out) =>
      pure
        ({ index := i, input := input, stage := s, claims := claims, body := rs.pass, target := target, witness := v },
          out)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.second?

/--
info: def Cryptix.CertiAkita.Book.level? : Cryptix.CertiAkita.BookWire.Profile →
  ℕ →
    Cryptix.CertiAkita.Book.Claim →
      Cryptix.CertiAkita.Book.Cursor → Option (Cryptix.CertiAkita.Book.Equation × Cryptix.CertiAkita.Book.Cursor) :=
fun p i input c => do
  let first ← Cryptix.CertiAkita.Book.first? p i (if i = 0 then c else Cryptix.CertiAkita.Book.bind c input)
  Cryptix.CertiAkita.Book.second? p i input first
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.level?

/--
info: structure Cryptix.CertiAkita.Book.Carry : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Carry.input : Cryptix.CertiAkita.Book.Claim
  Cryptix.CertiAkita.Book.Carry.cursor : Cryptix.CertiAkita.Book.Cursor
constructor:
  Cryptix.CertiAkita.Book.Carry.mk (input : Cryptix.CertiAkita.Book.Claim) (cursor : Cryptix.CertiAkita.Book.Cursor) :
    Cryptix.CertiAkita.Book.Carry
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Carry

/--
info: def Cryptix.CertiAkita.Book.advance? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Carry → ℕ → Option (Cryptix.CertiAkita.Book.Equation × Cryptix.CertiAkita.Book.Carry) :=
fun p x i => do
  let __x ← Cryptix.CertiAkita.Book.level? p i x.input x.cursor
  match __x with
    | (v, c) => pure (v, { input := v.next, cursor := c })
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.advance?

/--
info: def Cryptix.CertiAkita.Book.loop? : Cryptix.CertiAkita.BookWire.Profile →
  List ℕ →
    Cryptix.CertiAkita.Book.Carry → Option (List Cryptix.CertiAkita.Book.Equation × Cryptix.CertiAkita.Book.Carry) :=
fun p x x_1 =>
  List.brecOn (motive := fun x =>
    Cryptix.CertiAkita.Book.Carry → Option (List Cryptix.CertiAkita.Book.Equation × Cryptix.CertiAkita.Book.Carry)) x
    (Cryptix.CertiAkita.Book.loop?._f p) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.loop?

/--
info: structure Cryptix.CertiAkita.Book.Terminal : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Terminal.input : Cryptix.CertiAkita.Book.Claim
  Cryptix.CertiAkita.Book.Terminal.data : Cryptix.CertiAkita.BookWire.Terminal
  Cryptix.CertiAkita.Book.Terminal.tape : ByteArray
  Cryptix.CertiAkita.Book.Terminal.state : Cryptix.CertiAkita.BookSponge.State
constructor:
  Cryptix.CertiAkita.Book.Terminal.mk (input : Cryptix.CertiAkita.Book.Claim)
    (data : Cryptix.CertiAkita.BookWire.Terminal) (tape : ByteArray) (state : Cryptix.CertiAkita.BookSponge.State) :
    Cryptix.CertiAkita.Book.Terminal
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Terminal

/--
info: def Cryptix.CertiAkita.Book.terminal? : Cryptix.CertiAkita.Fp128.Wire.Framed →
  Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.Book.Carry → Option Cryptix.CertiAkita.Book.Terminal :=
fun frame last carry => do
  let data ← Cryptix.CertiAkita.BookWire.terminal? frame
  guard ((last.stage.digest == some data.tDigest && carry.input.cm == data.t) = true)
  let __x ← Cryptix.CertiAkita.Book.fields? 320 (Cryptix.CertiAkita.Book.bind carry.cursor carry.input)
  match __x with
    | (e, c) => do
      let __x ← Cryptix.CertiAkita.Book.digest? c
      match __x with
        | (ed, c) => do
          let __x ← Cryptix.CertiAkita.Book.fold? c
          match __x with
            | (nonce, c) => do
              let __x ← Cryptix.CertiAkita.Book.challengeTape? 3 5360 c
              match __x with
                | (tape, c) => do
                  guard ((c.frames.isEmpty && data.e == e && data.eDigest == ed && data.foldNonce == nonce) = true)
                  pure
                      { input := carry.input, data := data, tape := tape,
                        state :=
                          Cryptix.CertiAkita.BookSponge.absorb c.state
                            (Cryptix.CertiAkita.Spongefish.bytesMsg frame.response) }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.terminal?

/--
info: structure Cryptix.CertiAkita.Book.Obligations : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Obligations.profile : Cryptix.CertiAkita.BookWire.Profile
  Cryptix.CertiAkita.Book.Obligations.frame : Cryptix.CertiAkita.Fp128.Wire.Framed
  Cryptix.CertiAkita.Book.Obligations.equations : List Cryptix.CertiAkita.Book.Equation
  Cryptix.CertiAkita.Book.Obligations.terminal : Cryptix.CertiAkita.Book.Terminal
constructor:
  Cryptix.CertiAkita.Book.Obligations.mk (profile : Cryptix.CertiAkita.BookWire.Profile)
    (frame : Cryptix.CertiAkita.Fp128.Wire.Framed) (equations : List Cryptix.CertiAkita.Book.Equation)
    (terminal : Cryptix.CertiAkita.Book.Terminal) : Cryptix.CertiAkita.Book.Obligations
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Obligations

/--
info: def Cryptix.CertiAkita.Book.replay? : Cryptix.CertiAkita.WideAir.Frame → Option Cryptix.CertiAkita.Book.Obligations :=
fun o => do
  let p ← Cryptix.CertiAkita.BookWire.Profile.ofNv? o.nv
  let point ← o.point?
  let __x ← Cryptix.CertiAkita.Book.open? p o
  match __x with
    | (frame, c) =>
      have start := { input := { cm := o.group, point := point, value := o.value }, cursor := c };
      do
      let __x ← Cryptix.CertiAkita.Book.loop? p (List.range (Cryptix.CertiAkita.Book.formats p).size) start
      match __x with
        | (eqs, last) => do
          let top ← eqs.getLast?
          let terminal ← Cryptix.CertiAkita.Book.terminal? frame top last
          pure { profile := p, frame := frame, equations := eqs, terminal := terminal }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.replay?

/--
info: def Cryptix.CertiAkita.Book.rounds : Cryptix.CertiAkita.BookWire.Profile → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 => 28
  | Cryptix.CertiAkita.BookWire.Profile.nv30 => 27
  | Cryptix.CertiAkita.BookWire.Profile.nv28 => 26
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.rounds

/--
info: def Cryptix.CertiAkita.Book.low : Cryptix.CertiAkita.BookWire.Profile → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 => 7
  | Cryptix.CertiAkita.BookWire.Profile.nv30 => 7
  | Cryptix.CertiAkita.BookWire.Profile.nv28 => 6
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.low

/--
info: def Cryptix.CertiAkita.Book.tapeLen : Cryptix.CertiAkita.BookWire.Profile → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 => 33024
  | Cryptix.CertiAkita.BookWire.Profile.nv30 => 16512
  | Cryptix.CertiAkita.BookWire.Profile.nv28 => 8192
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.tapeLen

/--
info: structure Cryptix.CertiAkita.Book.Setup : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Setup.payload : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.Setup.responseNonce : ℕ
  Cryptix.CertiAkita.Book.Setup.tape : ByteArray
  Cryptix.CertiAkita.Book.Setup.nextWitness : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.Setup.alpha : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.Setup.tau0 : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.Setup.tau1 : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.Setup.remaining : Cryptix.CertiAkita.Book.Cursor
constructor:
  Cryptix.CertiAkita.Book.Setup.mk (payload : Array Cryptix.CertiAkita.Fp128.F) (responseNonce : ℕ) (tape : ByteArray)
    (nextWitness : Array Cryptix.CertiAkita.Fp128.F) (alpha : Cryptix.CertiAkita.Fp128.F)
    (tau0 tau1 : Array Cryptix.CertiAkita.Fp128.F) (remaining : Cryptix.CertiAkita.Book.Cursor) :
    Cryptix.CertiAkita.Book.Setup
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Setup

/--
info: def Cryptix.CertiAkita.Book.foldTape? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Cursor →
    Option (Array Cryptix.CertiAkita.Fp128.F × ℕ × ByteArray × Cryptix.CertiAkita.Book.Cursor) :=
fun p c => do
  let __x ← Cryptix.CertiAkita.Book.fields? 16 c
  match __x with
    | (payload, c) => do
      let __x ← Cryptix.CertiAkita.Book.fold? c
      match __x with
        | (v, c) => do
          let __x ←
            Cryptix.CertiAkita.Book.challengeTape? (if p = Cryptix.CertiAkita.BookWire.Profile.nv32 then 10 else 9)
                (Cryptix.CertiAkita.Book.tapeLen p) c
          match __x with
            | (tape, c) => pure (payload, v, tape, c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.foldTape?

/--
info: def Cryptix.CertiAkita.Book.setup? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Cursor → Option Cryptix.CertiAkita.Book.Setup :=
fun p c => do
  let __x ← Cryptix.CertiAkita.Book.foldTape? p c
  match __x with
    | (payload, v, tape, c) => do
      let __x ← Cryptix.CertiAkita.Book.fields? 16 c
      match __x with
        | (next, c) => do
          let __x ← Cryptix.CertiAkita.Book.scalar? 11 c
          match __x with
            | (alpha, c) => do
              let __x ← Cryptix.CertiAkita.Book.draw? 5 (Cryptix.CertiAkita.Book.rounds p) c
              match __x with
                | (tau0, c) => do
                  let __x ← Cryptix.CertiAkita.Book.draw? 3 4 c
                  match __x with
                    | (tau1, c) =>
                      pure
                        { payload := payload, responseNonce := v, tape := tape, nextWitness := next, alpha := alpha,
                          tau0 := tau0, tau1 := tau1, remaining := c }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.setup?

/--
info: structure Cryptix.CertiAkita.Book.Rounds : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Rounds.bodies : Array (Array Cryptix.CertiAkita.Fp128.F)
  Cryptix.CertiAkita.Book.Rounds.challenges : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.Rounds.remaining : Cryptix.CertiAkita.Book.Cursor
constructor:
  Cryptix.CertiAkita.Book.Rounds.mk (bodies : Array (Array Cryptix.CertiAkita.Fp128.F))
    (challenges : Array Cryptix.CertiAkita.Fp128.F) (remaining : Cryptix.CertiAkita.Book.Cursor) :
    Cryptix.CertiAkita.Book.Rounds
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Rounds

/--
info: def Cryptix.CertiAkita.Book.receive? : ℕ →
  ℕ → ℕ → Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Book.Cursor → Option Cryptix.CertiAkita.Book.Rounds :=
fun n degree work claim c =>
  have current := c.feed (Cryptix.CertiAkita.Fp128.le 16 ↑claim);
  have bodies := Array.mkEmpty n;
  have challenges := Array.mkEmpty n;
  do
  let __s ←
    forIn [:n] (current, bodies, challenges) fun x __s =>
        have current := __s.1;
        have __s := __s.2;
        have bodies := __s.1;
        have challenges := __s.2;
        do
        let __x ← Cryptix.CertiAkita.Book.fields? degree current
        match __x with
          | (body, next) => do
            let __x ← Cryptix.CertiAkita.Book.scalar? work next
            match __x with
              | (r, next) =>
                have bodies := bodies.push body;
                have challenges := challenges.push r;
                have current := next;
                pure (ForInStep.yield (current, bodies, challenges))
  have current : Cryptix.CertiAkita.Book.Cursor := __s.1
  have __s : Array (Array Cryptix.CertiAkita.Fp128.F) × Array Cryptix.CertiAkita.Fp128.F := __s.2
  have bodies : Array (Array Cryptix.CertiAkita.Fp128.F) := __s.1
  have challenges : Array Cryptix.CertiAkita.Fp128.F := __s.2
  pure { bodies := bodies, challenges := challenges, remaining := current }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.receive?

/--
info: def Cryptix.CertiAkita.Book.value? : Cryptix.CertiAkita.Book.Cursor →
  Option (Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Book.Cursor) :=
fun c => do
  let __x ← Cryptix.CertiAkita.Book.fields? 1 c
  match __x with
    | (xs, t) => do
      let v ← xs[0]?
      pure (v, t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.value?

/--
info: structure Cryptix.CertiAkita.Book.StageOne : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.StageOne.initial : Cryptix.CertiAkita.Book.Setup
  Cryptix.CertiAkita.Book.StageOne.range : Cryptix.CertiAkita.Book.Rounds
  Cryptix.CertiAkita.Book.StageOne.image : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.StageOne.binary : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.StageOne.mix : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.Book.StageOne.remaining : Cryptix.CertiAkita.Book.Cursor
constructor:
  Cryptix.CertiAkita.Book.StageOne.mk (initial : Cryptix.CertiAkita.Book.Setup) (range : Cryptix.CertiAkita.Book.Rounds)
    (image binary mix : Cryptix.CertiAkita.Fp128.F) (remaining : Cryptix.CertiAkita.Book.Cursor) :
    Cryptix.CertiAkita.Book.StageOne
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.StageOne

/--
info: def Cryptix.CertiAkita.Book.stageOne? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Setup → Option Cryptix.CertiAkita.Book.StageOne :=
fun p s => do
  let range ← Cryptix.CertiAkita.Book.receive? (Cryptix.CertiAkita.Book.rounds p) 4 3 0 s.remaining
  let __x ← Cryptix.CertiAkita.Book.value? range.remaining
  match __x with
    | (image, c) => do
      guard
          (Cryptix.CertiAkita.BookSum.root (Cryptix.CertiAkita.Book.rounds p) (Cryptix.CertiAkita.Book.low p) s.tau0
              range.bodies range.challenges image =
            true)
      let __x ← Cryptix.CertiAkita.Book.scalar? 1 c
      match __x with
        | (binary, c) => do
          let __x ← Cryptix.CertiAkita.Book.scalar? 1 c
          match __x with
            | (mix, c) =>
              pure { initial := s, range := range, image := image, binary := binary, mix := mix, remaining := c }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.stageOne?

/--
info: def Cryptix.CertiAkita.Book.root? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.WideAir.Frame → Option Cryptix.CertiAkita.Book.StageOne :=
fun p o => do
  let __x ← Cryptix.CertiAkita.Book.open? p o
  match __x with
    | (fst, c) => do
      let s ← Cryptix.CertiAkita.Book.setup? p c
      Cryptix.CertiAkita.Book.stageOne? p s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.root?

/--
info: def Cryptix.CertiAkita.Book.descriptorHex : Cryptix.CertiAkita.BookWire.Profile → String :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 =>
    "060000000000000000000000000000000000000000000000ffffffffffffffffffffffff95dc7fe101000000000000000100000000000000030000000000000080000000000000000000000000000000020000000000000004000000000000009ddc1cc05ec1ed5ba6fce62810fa88d54ecfabb6b2e361b6e834af136a89eb850000000000000000ffa04f92538f2fec90d5b9e5c473f5f6b9d64a1969ff6f01993b145825d5984eb648c54d44f8117cd1046147935acd778912865899cb8cd6d6ef00afedc97fa128e335add986f07549e21658af4aee91a26be588da9c4502fa03a785548a2f56010000000000000001000000000000002000000000000000010000000000000001000000000000000000000000000000f947213107a880fedc8086299ceb0982ead30eb8205324d0ffe6fbfb27db954a"
  | Cryptix.CertiAkita.BookWire.Profile.nv28 =>
    "060000000000000000000000000000000000000000000000ffffffffffffffffffffffff95dc7fe101000000000000000100000000000000030000000000000080000000000000000000000000000000020000000000000004000000000000009ddc1cc05ec1ed5ba6fce62810fa88d54ecfabb6b2e361b6e834af136a89eb850000000000000000d8dc66b2debdd027f7b6549ef6f576dc501b67bbfa21604ebfd93af7e03450bc6095bfafbc125eeeba5fd6952308c01892f365afc62cb684f5e7351c1281733abd0ba8600a7c4d91635c1fcc0b1e3da25f56f07b3be65f54ac946c5ea07820f8010000000000000001000000000000001c00000000000000010000000000000001000000000000000000000000000000837c4c2c6fca27e033c1965386506911460ab699d8f02cecc4a3f2c02a3cf7f2"
  | Cryptix.CertiAkita.BookWire.Profile.nv30 =>
    "060000000000000000000000000000000000000000000000ffffffffffffffffffffffff95dc7fe101000000000000000100000000000000030000000000000080000000000000000000000000000000020000000000000004000000000000009ddc1cc05ec1ed5ba6fce62810fa88d54ecfabb6b2e361b6e834af136a89eb8500000000000000009e49a98c7647c2ebef349c73b0c9edd83e5f0e18fee296de70afc2cafb3d98f247375109d39f137224a33457879a07a318f0d7b26b86e10db6c1600f2d60778135ff93a159651c2f922a295e1e3861b82b53e9d557f3e89acad4866fff94c26a010000000000000001000000000000001e0000000000000001000000000000000100000000000000000000000000000034f8223bac7ae6e7789b0912e6d1d38c5767e9dd4907b292d11baf2a7519010f"
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.descriptorHex

/--
info: def Cryptix.CertiAkita.Book.descriptor : Cryptix.CertiAkita.BookWire.Profile → ByteArray :=
fun p =>
  have cs := (Cryptix.CertiAkita.Book.descriptorHex p).toList.toArray;
  {
    data :=
      Array.ofFn fun i =>
        (16 * Cryptix.CertiWHIR.Hop3Air.hexNibble (cs.getD (2 * ↑i) '0') +
            Cryptix.CertiWHIR.Hop3Air.hexNibble (cs.getD (2 * ↑i + 1) '0')).toUInt8 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.descriptor

/--
info: def Cryptix.CertiAkita.Book.encode : Array Cryptix.CertiAkita.Fp128.F → ByteArray :=
fun xs => Array.foldl (fun b x => b ++ Cryptix.CertiAkita.Fp128.le 16 ↑x) ByteArray.empty xs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.encode

/--
info: def Cryptix.CertiAkita.Book.groupDigest? : Cryptix.CertiAkita.BookWire.Profile →
  Array Cryptix.CertiAkita.Fp128.F → Option ByteArray :=
fun p group => do
  let profile ← Cryptix.CertiAkita.WideAir.profile? p.nv
  guard ((group.size == 16) = true)
  have canonical : ByteArray := profile.extract 68 283 ++ Cryptix.CertiAkita.Book.encode group
  have tag : ByteArray := "akita-pcs/commitment-digest/v8".toUTF8 ++ Cryptix.CertiAkita.Fp128.le 2 0
  pure (Cryptix.Sha3.sha3_256 (tag ++ canonical))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.groupDigest?

/--
info: def Cryptix.CertiAkita.Book.protocol : Cryptix.CertiAkita.BookWire.Profile → ByteArray :=
fun p =>
  "akita-pcs/transcript/v8/sha3".toUTF8 ++ Cryptix.CertiAkita.Fp128.le 4 0 ++
    Cryptix.CertiAkita.Spongefish.bytesMsg (Cryptix.CertiAkita.Book.descriptor p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.protocol

/--
info: def Cryptix.CertiAkita.Book.startAt? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.WideAir.Frame →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiFRI.P3.Digest64 → Option Cryptix.CertiAkita.BookSponge.State :=
fun p o point session => do
  guard ((o.nv == p.nv && point.size == p.nv) = true)
  let cm ← Cryptix.CertiAkita.Book.groupDigest? p o.group
  have bytes : ByteArray :=
    Cryptix.CertiAkita.Book.protocol p ++ cm ++ Cryptix.CertiAkita.Book.encode point ++
      Cryptix.CertiAkita.Fp128.le 16 ↑o.value
  pure (Cryptix.CertiAkita.BookSponge.absorb (Cryptix.CertiAkita.BookSponge.init session.toBytes) bytes)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.startAt?

/--
info: def Cryptix.CertiAkita.Book.start? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.WideAir.Frame → Option Cryptix.CertiAkita.BookSponge.State :=
fun p o => do
  let __do_lift ← o.point?
  Cryptix.CertiAkita.Book.startAt? p o __do_lift o.session
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.start?

/--
info: structure Cryptix.CertiAkita.Book.Cursor : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Book.Cursor.state : Cryptix.CertiAkita.BookSponge.State
  Cryptix.CertiAkita.Book.Cursor.frames : List Cryptix.CertiAkita.Fp128.Wire.Frame
constructor:
  Cryptix.CertiAkita.Book.Cursor.mk (state : Cryptix.CertiAkita.BookSponge.State)
    (frames : List Cryptix.CertiAkita.Fp128.Wire.Frame) : Cryptix.CertiAkita.Book.Cursor
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Cursor

/--
info: def Cryptix.CertiAkita.Book.Cursor.feed : Cryptix.CertiAkita.Book.Cursor → ByteArray → Cryptix.CertiAkita.Book.Cursor :=
fun c bytes => { state := Cryptix.CertiAkita.BookSponge.absorb c.state bytes, frames := c.frames }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Cursor.feed

/--
info: def Cryptix.CertiAkita.Book.fields? : ℕ →
  Cryptix.CertiAkita.Book.Cursor → Option (Array Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Book.Cursor) :=
fun n c =>
  match c.frames with
  | f :: fs => do
    guard (decide (f.site = Cryptix.CertiAkita.Fp128.Wire.Site.fields n) = true)
    match f.message with
      | Cryptix.CertiAkita.Fp128.Wire.Message.fields xs => do
        guard ((xs.size == n) = true)
        have next : Cryptix.CertiAkita.Book.Cursor := { state := c.state, frames := fs }
        pure (xs, if n = 0 then next else next.feed (Cryptix.CertiAkita.Book.encode xs))
      | x => none
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.fields?

/--
info: def Cryptix.CertiAkita.Book.fold? : Cryptix.CertiAkita.Book.Cursor → Option (ℕ × Cryptix.CertiAkita.Book.Cursor) :=
fun c =>
  match c.frames with
  | f :: fs => do
    guard (decide (f.site = Cryptix.CertiAkita.Fp128.Wire.Site.fold) = true)
    match f.message with
      | Cryptix.CertiAkita.Fp128.Wire.Message.nonce v => do
        guard (v < 2 ^ 12)
        pure
            (v,
              { state := Cryptix.CertiAkita.BookSponge.absorb c.state (Cryptix.CertiAkita.Fp128.le 8 v), frames := fs })
      | x => none
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.fold?

/--
info: def Cryptix.CertiAkita.Book.work? : ℕ → Cryptix.CertiAkita.Book.Cursor → Option Cryptix.CertiAkita.Book.Cursor :=
fun bits c =>
  if bits = 0 then pure c
  else
    match c.frames with
    | f :: fs => do
      guard (decide (f.site = Cryptix.CertiAkita.Fp128.Wire.Site.work bits) = true)
      match f.message with
        | Cryptix.CertiAkita.Fp128.Wire.Message.nonce v => do
          let s ← Cryptix.CertiAkita.BookSponge.checkGrind? c.state bits v
          pure { state := s, frames := fs }
        | x => none
    | x => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.work?

/--
info: def Cryptix.CertiAkita.Book.draw? : ℕ →
  ℕ → Cryptix.CertiAkita.Book.Cursor → Option (Array Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Book.Cursor) :=
fun bits n c => do
  let ready ← Cryptix.CertiAkita.Book.work? bits c
  let __x ← Cryptix.CertiAkita.BookSponge.draws? ready.state n
  match __x with
    | (v, s) => pure (v, { state := s, frames := ready.frames })
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.draw?

/--
info: def Cryptix.CertiAkita.Book.scalar? : ℕ →
  Cryptix.CertiAkita.Book.Cursor → Option (Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Book.Cursor) :=
fun bits c => do
  let __x ← Cryptix.CertiAkita.Book.draw? bits 1 c
  match __x with
    | (xs, next) => do
      let v ← xs[0]?
      pure (v, next)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.scalar?

/--
info: def Cryptix.CertiAkita.Book.challengeTape? : ℕ →
  ℕ → Cryptix.CertiAkita.Book.Cursor → Option (ByteArray × Cryptix.CertiAkita.Book.Cursor) :=
fun bits len c => do
  let ready ← Cryptix.CertiAkita.Book.work? bits c
  match Cryptix.CertiAkita.BookSponge.squeeze ready.state len with
    | (tape, s) => pure (tape, { state := s, frames := ready.frames })
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.challengeTape?

/--
info: def Cryptix.CertiAkita.Book.open? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.WideAir.Frame → Option (Cryptix.CertiAkita.Fp128.Wire.Framed × Cryptix.CertiAkita.Book.Cursor) :=
fun p o => do
  let state ← Cryptix.CertiAkita.Book.start? p o
  let frame ← Cryptix.CertiAkita.BookWire.parse p o.proof
  pure (frame, { state := state, frames := frame.messages.toList })
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.open?

/--
info: def Cryptix.CertiAkita.Book.close : Cryptix.CertiAkita.Book.Checked → Bool :=
fun c =>
  have p := c.transcript.profile;
  match Cryptix.CertiAkita.BookSetup.derive? p with
  | none => false
  | some setup =>
    decide
        (Cryptix.CertiAkita.BookSetup.small? setup = Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed) &&
      Cryptix.CertiAkita.BookOracle.checkAll p c.transcript.equations (Cryptix.CertiAkita.BookScan.weights? p setup)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.close

/--
info: def Cryptix.CertiAkita.Book.verifyFrame? : Cryptix.CertiAkita.WideAir.Frame → Option Cryptix.CertiAkita.Book.Checked :=
fun f => Option.filter Cryptix.CertiAkita.Book.close (Cryptix.CertiAkita.Book.checkpoint? f)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.verifyFrame?

/--
info: def Cryptix.CertiAkita.Book.verifyOpening : Cryptix.CertiAkita.WideAir.Public → ByteArray → ByteArray → Bool :=
fun x ctx pcs =>
  match Cryptix.CertiAkita.WideAir.shape? x ctx with
  | none => false
  | some s =>
    match Cryptix.CertiAkita.WideAir.readFrame? s ctx pcs with
    | none => false
    | some p => (Cryptix.CertiAkita.Book.verifyFrame? p).isSome
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.verifyOpening

/--
info: def Cryptix.CertiAkita.Book.reduceWith : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    ByteArray → ByteArray → ByteArray → Option Cryptix.CertiAkita.WideAir.Obligations :=
fun H x ctx pcs air => do
  let o ← Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air
  guard ((Cryptix.CertiAkita.Book.verifyFrame? o.pcs).isSome = true)
  pure o
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.reduceWith

/--
info: def Cryptix.CertiAkita.BookWire.parse : Cryptix.CertiAkita.BookWire.Profile →
  ByteArray → Option Cryptix.CertiAkita.Fp128.Wire.Framed :=
fun p bs => Cryptix.CertiAkita.BookWire.parseSites (Cryptix.CertiAkita.BookWire.sites p) bs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.parse

/--
info: def Cryptix.CertiAkita.BookWire.check : Cryptix.CertiAkita.BookWire.Profile → ByteArray → Bool :=
fun p bs => (Cryptix.CertiAkita.BookWire.parse p bs).isSome
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.check

/--
info: def Cryptix.CertiAkita.BookWire.parseNv : ℕ → ByteArray → Option Cryptix.CertiAkita.Fp128.Wire.Framed :=
fun n bs => (Cryptix.CertiAkita.BookWire.Profile.ofNv? n).bind fun p => Cryptix.CertiAkita.BookWire.parse p bs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.parseNv

/--
info: def Cryptix.CertiAkita.BookWire.checkNv : ℕ → ByteArray → Bool :=
fun n bs => (Cryptix.CertiAkita.BookWire.parseNv n bs).isSome
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.checkNv

/--
info: def Cryptix.CertiAkita.BookWire.capBytes : List Cryptix.CertiAkita.Fp128.Wire.Site → ℕ :=
fun ss => (List.map Cryptix.CertiAkita.Fp128.Wire.Site.maxBytes ss).sum + 4 + Cryptix.CertiAkita.Rice.maxBytes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.capBytes

/--
info: def Cryptix.CertiAkita.BookWire.parseSites : List Cryptix.CertiAkita.Fp128.Wire.Site →
  ByteArray → Option Cryptix.CertiAkita.Fp128.Wire.Framed :=
fun ss bs =>
  if bs.size ≤ Cryptix.CertiAkita.BookWire.capBytes ss then do
    let __x ← Cryptix.CertiAkita.BookWire.readPrefix ss bs
    match __x with
      | (frames, j) => Cryptix.CertiAkita.BookWire.finish?✝ bs frames j
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.parseSites

/--
info: structure Cryptix.CertiAkita.BookWire.Valid (ss : List Cryptix.CertiAkita.Fp128.Wire.Site) (bs : ByteArray)
  (f : Cryptix.CertiAkita.Fp128.Wire.Framed) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.BookWire.Valid.cap : bs.size ≤ Cryptix.CertiAkita.BookWire.capBytes ss
  Cryptix.CertiAkita.BookWire.Valid.hasWord : 4 ≤ f.responseOffset
  Cryptix.CertiAkita.BookWire.Valid.frames : Cryptix.CertiAkita.BookWire.Prefix bs 0 ss f.messages.toList
      (f.responseOffset - 4)
  Cryptix.CertiAkita.BookWire.Valid.word : bs.extract (f.responseOffset - 4) f.responseOffset =
      Cryptix.CertiAkita.Fp128.le 4 f.response.size
  Cryptix.CertiAkita.BookWire.Valid.body : bs.extract f.responseOffset bs.size = f.response
  Cryptix.CertiAkita.BookWire.Valid.eof : f.responseOffset + f.response.size = bs.size
  Cryptix.CertiAkita.BookWire.Valid.decoded : Cryptix.CertiAkita.Rice.decode f.response = some f.coordinates
constructor:
  Cryptix.CertiAkita.BookWire.Valid.mk {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {bs : ByteArray}
    {f : Cryptix.CertiAkita.Fp128.Wire.Framed} (cap : bs.size ≤ Cryptix.CertiAkita.BookWire.capBytes ss)
    (hasWord : 4 ≤ f.responseOffset)
    (frames : Cryptix.CertiAkita.BookWire.Prefix bs 0 ss f.messages.toList (f.responseOffset - 4))
    (word : bs.extract (f.responseOffset - 4) f.responseOffset = Cryptix.CertiAkita.Fp128.le 4 f.response.size)
    (body : bs.extract f.responseOffset bs.size = f.response) (eof : f.responseOffset + f.response.size = bs.size)
    (decoded : Cryptix.CertiAkita.Rice.decode f.response = some f.coordinates) :
    Cryptix.CertiAkita.BookWire.Valid ss bs f
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.Valid

/--
info: def Cryptix.CertiAkita.BookWire.nonceBytes : ℕ → ByteArray :=
fun v => Cryptix.CertiAkita.BookWire.nonceBytes.emit 10 v ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.nonceBytes

/--
info: def Cryptix.CertiAkita.BookWire.messageBytes : Cryptix.CertiAkita.Fp128.Wire.Message → ByteArray :=
fun x =>
  match x with
  | Cryptix.CertiAkita.Fp128.Wire.Message.fields xs =>
    Array.foldl (fun bs x => bs ++ Cryptix.CertiAkita.Fp128.le 16 ↑x) ByteArray.empty xs
  | Cryptix.CertiAkita.Fp128.Wire.Message.nonce x => Cryptix.CertiAkita.BookWire.nonceBytes x
  | Cryptix.CertiAkita.Fp128.Wire.Message.digest bs => bs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.messageBytes

/--
info: def Cryptix.CertiAkita.BookWire.fits : Cryptix.CertiAkita.Fp128.Wire.Site →
  Cryptix.CertiAkita.Fp128.Wire.Message → Bool :=
fun x x_1 =>
  match x, x_1 with
  | Cryptix.CertiAkita.Fp128.Wire.Site.fields n, Cryptix.CertiAkita.Fp128.Wire.Message.fields xs => xs.size == n
  | Cryptix.CertiAkita.Fp128.Wire.Site.fold, Cryptix.CertiAkita.Fp128.Wire.Message.nonce x => decide (x < 2 ^ 12)
  | Cryptix.CertiAkita.Fp128.Wire.Site.work bits, Cryptix.CertiAkita.Fp128.Wire.Message.nonce x =>
    decide (bits ≤ 57 ∧ x < 2 ^ (bits + 7))
  | Cryptix.CertiAkita.Fp128.Wire.Site.digest, Cryptix.CertiAkita.Fp128.Wire.Message.digest bs => bs.size == 32
  | x, x_2 => false
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.fits

/--
info: structure Cryptix.CertiAkita.BookWire.At (bs : ByteArray) (i : ℕ) (s : Cryptix.CertiAkita.Fp128.Wire.Site)
  (f : Cryptix.CertiAkita.Fp128.Wire.Frame) : Prop
number of parameters: 4
fields:
  Cryptix.CertiAkita.BookWire.At.read : Cryptix.CertiAkita.Fp128.Wire.readFrame bs i s = some f
  Cryptix.CertiAkita.BookWire.At.site : f.site = s
  Cryptix.CertiAkita.BookWire.At.shape : Cryptix.CertiAkita.BookWire.fits s f.message = true
  Cryptix.CertiAkita.BookWire.At.offset : f.offset = i
  Cryptix.CertiAkita.BookWire.At.ordered : i ≤ f.stop
  Cryptix.CertiAkita.BookWire.At.bound : f.stop ≤ bs.size
  Cryptix.CertiAkita.BookWire.At.bytes : bs.extract i f.stop = Cryptix.CertiAkita.BookWire.messageBytes f.message
constructor:
  Cryptix.CertiAkita.BookWire.At.mk {bs : ByteArray} {i : ℕ} {s : Cryptix.CertiAkita.Fp128.Wire.Site}
    {f : Cryptix.CertiAkita.Fp128.Wire.Frame} (read : Cryptix.CertiAkita.Fp128.Wire.readFrame bs i s = some f)
    (site : f.site = s) (shape : Cryptix.CertiAkita.BookWire.fits s f.message = true) (offset : f.offset = i)
    (ordered : i ≤ f.stop) (bound : f.stop ≤ bs.size)
    (bytes : bs.extract i f.stop = Cryptix.CertiAkita.BookWire.messageBytes f.message) :
    Cryptix.CertiAkita.BookWire.At bs i s f
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.At

/--
info: inductive Cryptix.CertiAkita.BookWire.Prefix : ByteArray →
  ℕ → List Cryptix.CertiAkita.Fp128.Wire.Site → List Cryptix.CertiAkita.Fp128.Wire.Frame → ℕ → Prop
number of parameters: 1
constructors:
Cryptix.CertiAkita.BookWire.Prefix.nil : ∀ {bs : ByteArray} (i : ℕ), Cryptix.CertiAkita.BookWire.Prefix bs i [] [] i
Cryptix.CertiAkita.BookWire.Prefix.cons : ∀ {bs : ByteArray} {i j : ℕ} {s : Cryptix.CertiAkita.Fp128.Wire.Site}
  {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {f : Cryptix.CertiAkita.Fp128.Wire.Frame}
  {fs : List Cryptix.CertiAkita.Fp128.Wire.Frame},
  Cryptix.CertiAkita.BookWire.At bs i s f →
    Cryptix.CertiAkita.BookWire.Prefix bs f.stop ss fs j → Cryptix.CertiAkita.BookWire.Prefix bs i (s :: ss) (f :: fs) j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.Prefix

/--
info: def Cryptix.CertiAkita.BookWire.encodeMessages : List Cryptix.CertiAkita.Fp128.Wire.Message → ByteArray :=
fun x => List.brecOn x Cryptix.CertiAkita.BookWire.encodeMessages._f
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.encodeMessages

/--
info: def Cryptix.CertiAkita.BookWire.readPrefix : List Cryptix.CertiAkita.Fp128.Wire.Site →
  ByteArray → Option (Array Cryptix.CertiAkita.Fp128.Wire.Frame × ℕ) :=
fun ss bs => Cryptix.CertiAkita.BookWire.scan✝ bs ss 0 (Array.mkEmpty ss.length)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.readPrefix

/--
info: inductive Cryptix.CertiAkita.BookWire.Profile : Type
number of parameters: 0
constructors:
Cryptix.CertiAkita.BookWire.Profile.nv32 : Cryptix.CertiAkita.BookWire.Profile
Cryptix.CertiAkita.BookWire.Profile.nv30 : Cryptix.CertiAkita.BookWire.Profile
Cryptix.CertiAkita.BookWire.Profile.nv28 : Cryptix.CertiAkita.BookWire.Profile
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.Profile

/--
info: def Cryptix.CertiAkita.BookWire.Profile.nv : Cryptix.CertiAkita.BookWire.Profile → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 => 32
  | Cryptix.CertiAkita.BookWire.Profile.nv30 => 30
  | Cryptix.CertiAkita.BookWire.Profile.nv28 => 28
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.Profile.nv

/--
info: def Cryptix.CertiAkita.BookWire.Profile.ofNv? : ℕ → Option Cryptix.CertiAkita.BookWire.Profile :=
fun n =>
  if n = 32 then some Cryptix.CertiAkita.BookWire.Profile.nv32
  else
    if n = 30 then some Cryptix.CertiAkita.BookWire.Profile.nv30
    else if n = 28 then some Cryptix.CertiAkita.BookWire.Profile.nv28 else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.Profile.ofNv?

/--
info: def Cryptix.CertiAkita.BookWire.levels : Cryptix.CertiAkita.BookWire.Profile →
  List (List Cryptix.CertiAkita.Fp128.Wire.Site) :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 =>
    [Cryptix.CertiAkita.BookWire.single✝ 28 10 16 11, Cryptix.CertiAkita.BookWire.single✝ 24 8 16 10,
      Cryptix.CertiAkita.BookWire.single✝ 21 6 16 7, Cryptix.CertiAkita.BookWire.single✝ 20 5 16 7,
      Cryptix.CertiAkita.BookWire.transition✝ Cryptix.CertiAkita.BookWire.Profile.nv32,
      Cryptix.CertiAkita.BookWire.norm✝ false, Cryptix.CertiAkita.BookWire.norm✝ true,
      [Cryptix.CertiAkita.Fp128.Wire.Site.fields 320, Cryptix.CertiAkita.Fp128.Wire.Site.digest,
        Cryptix.CertiAkita.Fp128.Wire.Site.fold, Cryptix.CertiAkita.Fp128.Wire.Site.work 3]]
  | Cryptix.CertiAkita.BookWire.Profile.nv30 =>
    [Cryptix.CertiAkita.BookWire.single✝ 27 9 16 11, Cryptix.CertiAkita.BookWire.single✝ 23 8 16 8,
      Cryptix.CertiAkita.BookWire.single✝ 21 6 16 7, Cryptix.CertiAkita.BookWire.single✝ 20 5 16 7,
      Cryptix.CertiAkita.BookWire.transition✝ Cryptix.CertiAkita.BookWire.Profile.nv30,
      Cryptix.CertiAkita.BookWire.norm✝ false, Cryptix.CertiAkita.BookWire.norm✝ true,
      [Cryptix.CertiAkita.Fp128.Wire.Site.fields 320, Cryptix.CertiAkita.Fp128.Wire.Site.digest,
        Cryptix.CertiAkita.Fp128.Wire.Site.fold, Cryptix.CertiAkita.Fp128.Wire.Site.work 3]]
  | Cryptix.CertiAkita.BookWire.Profile.nv28 =>
    [Cryptix.CertiAkita.BookWire.single✝ 26 9 16 11, Cryptix.CertiAkita.BookWire.single✝ 23 7 16 8,
      Cryptix.CertiAkita.BookWire.single✝ 21 6 64 7,
      Cryptix.CertiAkita.BookWire.transition✝ Cryptix.CertiAkita.BookWire.Profile.nv28,
      Cryptix.CertiAkita.BookWire.norm✝ false, Cryptix.CertiAkita.BookWire.norm✝ true,
      [Cryptix.CertiAkita.Fp128.Wire.Site.fields 320, Cryptix.CertiAkita.Fp128.Wire.Site.digest,
        Cryptix.CertiAkita.Fp128.Wire.Site.fold, Cryptix.CertiAkita.Fp128.Wire.Site.work 3]]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.levels

/--
info: def Cryptix.CertiAkita.BookWire.sites : Cryptix.CertiAkita.BookWire.Profile → List Cryptix.CertiAkita.Fp128.Wire.Site :=
fun p => (Cryptix.CertiAkita.BookWire.levels p).flatten
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.sites

/--
info: def Cryptix.CertiAkita.BookWire.levelCounts : Cryptix.CertiAkita.BookWire.Profile → List ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 => [123, 107, 95, 91, 127, 155, 156, 4]
  | Cryptix.CertiAkita.BookWire.Profile.nv30 => [119, 103, 95, 91, 127, 155, 156, 4]
  | Cryptix.CertiAkita.BookWire.Profile.nv28 => [115, 103, 95, 131, 155, 156, 4]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.levelCounts

/--
info: def Cryptix.CertiAkita.BookWire.frameCount : Cryptix.CertiAkita.BookWire.Profile → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 => 858
  | Cryptix.CertiAkita.BookWire.Profile.nv30 => 850
  | Cryptix.CertiAkita.BookWire.Profile.nv28 => 759
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.frameCount

/--
info: structure Cryptix.CertiAkita.BookWire.Terminal : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookWire.Terminal.t : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookWire.Terminal.tDigest : ByteArray
  Cryptix.CertiAkita.BookWire.Terminal.e : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookWire.Terminal.eDigest : ByteArray
  Cryptix.CertiAkita.BookWire.Terminal.foldNonce : ℕ
  Cryptix.CertiAkita.BookWire.Terminal.workNonce : ℕ
  Cryptix.CertiAkita.BookWire.Terminal.z : Array ℤ
constructor:
  Cryptix.CertiAkita.BookWire.Terminal.mk (t : Array Cryptix.CertiAkita.Fp128.F) (tDigest : ByteArray)
    (e : Array Cryptix.CertiAkita.Fp128.F) (eDigest : ByteArray) (foldNonce workNonce : ℕ) (z : Array ℤ) :
    Cryptix.CertiAkita.BookWire.Terminal
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.Terminal

/--
info: def Cryptix.CertiAkita.BookWire.fromEnd? : Cryptix.CertiAkita.Fp128.Wire.Framed →
  ℕ → Option Cryptix.CertiAkita.Fp128.Wire.Message :=
fun f n =>
  if n ≤ f.messages.size then Option.map Cryptix.CertiAkita.Fp128.Wire.Frame.message f.messages[f.messages.size - n]?
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.fromEnd?

/--
info: def Cryptix.CertiAkita.BookWire.terminal? : Cryptix.CertiAkita.Fp128.Wire.Framed →
  Option Cryptix.CertiAkita.BookWire.Terminal :=
fun f => do
  let __x ← Cryptix.CertiAkita.BookWire.fromEnd? f 157
  match __x with
    | Cryptix.CertiAkita.Fp128.Wire.Message.fields t => do
      let __x ← Cryptix.CertiAkita.BookWire.fromEnd? f 156
      match __x with
        | Cryptix.CertiAkita.Fp128.Wire.Message.digest td => do
          let __x ← Cryptix.CertiAkita.BookWire.fromEnd? f 4
          match __x with
            | Cryptix.CertiAkita.Fp128.Wire.Message.fields e => do
              let __x ← Cryptix.CertiAkita.BookWire.fromEnd? f 3
              match __x with
                | Cryptix.CertiAkita.Fp128.Wire.Message.digest ed => do
                  let __x ← Cryptix.CertiAkita.BookWire.fromEnd? f 2
                  match __x with
                    | Cryptix.CertiAkita.Fp128.Wire.Message.nonce fold => do
                      let __x ← Cryptix.CertiAkita.BookWire.fromEnd? f 1
                      match __x with
                        | Cryptix.CertiAkita.Fp128.Wire.Message.nonce work =>
                          pure
                            { t := t, tDigest := td, e := e, eDigest := ed, foldNonce := fold, workNonce := work,
                              z := f.coordinates }
                        | x => none
                    | x => none
                | x => none
            | x => none
        | x => none
    | x => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.terminal?

/--
info: structure Cryptix.CertiAkita.BookWire.TerminalSpec (f : Cryptix.CertiAkita.Fp128.Wire.Framed)
  (v : Cryptix.CertiAkita.BookWire.Terminal) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.BookWire.TerminalSpec.t : Cryptix.CertiAkita.BookWire.fromEnd? f 157 =
        some (Cryptix.CertiAkita.Fp128.Wire.Message.fields v.t) ∧
      v.t.size = 5 * 4 * 64
  Cryptix.CertiAkita.BookWire.TerminalSpec.tDigest : Cryptix.CertiAkita.BookWire.fromEnd? f 156 =
        some (Cryptix.CertiAkita.Fp128.Wire.Message.digest v.tDigest) ∧
      v.tDigest.size = 32
  Cryptix.CertiAkita.BookWire.TerminalSpec.e : Cryptix.CertiAkita.BookWire.fromEnd? f 4 =
        some (Cryptix.CertiAkita.Fp128.Wire.Message.fields v.e) ∧
      v.e.size = 5 * 64
  Cryptix.CertiAkita.BookWire.TerminalSpec.eDigest : Cryptix.CertiAkita.BookWire.fromEnd? f 3 =
        some (Cryptix.CertiAkita.Fp128.Wire.Message.digest v.eDigest) ∧
      v.eDigest.size = 32
  Cryptix.CertiAkita.BookWire.TerminalSpec.fold : Cryptix.CertiAkita.BookWire.fromEnd? f 2 =
        some (Cryptix.CertiAkita.Fp128.Wire.Message.nonce v.foldNonce) ∧
      v.foldNonce < 2 ^ 12
  Cryptix.CertiAkita.BookWire.TerminalSpec.work : Cryptix.CertiAkita.BookWire.fromEnd? f 1 =
        some (Cryptix.CertiAkita.Fp128.Wire.Message.nonce v.workNonce) ∧
      v.workNonce < 2 ^ (3 + 7)
  Cryptix.CertiAkita.BookWire.TerminalSpec.z : v.z = f.coordinates
  Cryptix.CertiAkita.BookWire.TerminalSpec.rice : Cryptix.CertiAkita.Rice.decode f.response = some v.z
constructor:
  Cryptix.CertiAkita.BookWire.TerminalSpec.mk {f : Cryptix.CertiAkita.Fp128.Wire.Framed}
    {v : Cryptix.CertiAkita.BookWire.Terminal}
    (t :
      Cryptix.CertiAkita.BookWire.fromEnd? f 157 = some (Cryptix.CertiAkita.Fp128.Wire.Message.fields v.t) ∧
        v.t.size = 5 * 4 * 64)
    (tDigest :
      Cryptix.CertiAkita.BookWire.fromEnd? f 156 = some (Cryptix.CertiAkita.Fp128.Wire.Message.digest v.tDigest) ∧
        v.tDigest.size = 32)
    (e :
      Cryptix.CertiAkita.BookWire.fromEnd? f 4 = some (Cryptix.CertiAkita.Fp128.Wire.Message.fields v.e) ∧
        v.e.size = 5 * 64)
    (eDigest :
      Cryptix.CertiAkita.BookWire.fromEnd? f 3 = some (Cryptix.CertiAkita.Fp128.Wire.Message.digest v.eDigest) ∧
        v.eDigest.size = 32)
    (fold :
      Cryptix.CertiAkita.BookWire.fromEnd? f 2 = some (Cryptix.CertiAkita.Fp128.Wire.Message.nonce v.foldNonce) ∧
        v.foldNonce < 2 ^ 12)
    (work :
      Cryptix.CertiAkita.BookWire.fromEnd? f 1 = some (Cryptix.CertiAkita.Fp128.Wire.Message.nonce v.workNonce) ∧
        v.workNonce < 2 ^ (3 + 7))
    (z : v.z = f.coordinates) (rice : Cryptix.CertiAkita.Rice.decode f.response = some v.z) :
    Cryptix.CertiAkita.BookWire.TerminalSpec f v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookWire.TerminalSpec

/--
info: structure Cryptix.CertiAkita.Book.Transition (p : Cryptix.CertiAkita.BookWire.Profile) (i : ℕ)
  (x : Cryptix.CertiAkita.Book.Carry) (e : Cryptix.CertiAkita.Book.Equation) (y : Cryptix.CertiAkita.Book.Carry) : Prop
number of parameters: 5
fields:
  Cryptix.CertiAkita.Book.Transition.index : e.index = i
  Cryptix.CertiAkita.Book.Transition.source : e.input = x.input
  Cryptix.CertiAkita.Book.Transition.next : y.input = e.next
  Cryptix.CertiAkita.Book.Transition.range : Cryptix.CertiAkita.Book.FirstReceipt p i
      (if i = 0 then x.cursor else Cryptix.CertiAkita.Book.bind x.cursor x.input) e.stage
  Cryptix.CertiAkita.Book.Transition.cubic : ∃ l g t,
      Cryptix.CertiAkita.Book.SecondFacts p e y.cursor l g t ∧
        Cryptix.CertiAkita.Book.Received l.rounds 3 2 (Cryptix.CertiAkita.Book.linear e.claims e.stage)
            e.stage.remaining { bodies := e.body.bodies, challenges := e.body.challenges, remaining := t } ∧
          Cryptix.CertiAkita.Book.ValueTrace t e.witness y.cursor
constructor:
  Cryptix.CertiAkita.Book.Transition.mk {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
    {x : Cryptix.CertiAkita.Book.Carry} {e : Cryptix.CertiAkita.Book.Equation} {y : Cryptix.CertiAkita.Book.Carry}
    (index : e.index = i) (source : e.input = x.input) (next : y.input = e.next)
    (range :
      Cryptix.CertiAkita.Book.FirstReceipt p i
        (if i = 0 then x.cursor else Cryptix.CertiAkita.Book.bind x.cursor x.input) e.stage)
    (cubic :
      ∃ l g t,
        Cryptix.CertiAkita.Book.SecondFacts p e y.cursor l g t ∧
          Cryptix.CertiAkita.Book.Received l.rounds 3 2 (Cryptix.CertiAkita.Book.linear e.claims e.stage)
              e.stage.remaining { bodies := e.body.bodies, challenges := e.body.challenges, remaining := t } ∧
            Cryptix.CertiAkita.Book.ValueTrace t e.witness y.cursor) :
    Cryptix.CertiAkita.Book.Transition p i x e y
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Transition

/--
info: inductive Cryptix.CertiAkita.Book.History : Cryptix.CertiAkita.BookWire.Profile →
  List ℕ → Cryptix.CertiAkita.Book.Carry → List Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.Book.Carry → Prop
number of parameters: 1
constructors:
Cryptix.CertiAkita.Book.History.nil : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} (x : Cryptix.CertiAkita.Book.Carry),
  Cryptix.CertiAkita.Book.History p [] x [] x
Cryptix.CertiAkita.Book.History.cons : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ} {is : List ℕ}
  {x y z : Cryptix.CertiAkita.Book.Carry} {e : Cryptix.CertiAkita.Book.Equation}
  {es : List Cryptix.CertiAkita.Book.Equation},
  Cryptix.CertiAkita.Book.Transition p i x e y →
    Cryptix.CertiAkita.Book.History p is y es z → Cryptix.CertiAkita.Book.History p (i :: is) x (e :: es) z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.History

/--
info: def Cryptix.CertiAkita.Book.Sample : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation → Array Cryptix.CertiAkita.BookSparse.Challenge → Prop :=
fun p e cs =>
  ∃ l,
    Cryptix.CertiAkita.BookSparse.layout? p.nv e.index = some l ∧
      e.stage.prepared.tape.size = l.bytes ∧ cs.size = l.count ∧ ∀ c ∈ cs, l.Admissible c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Sample

/--
info: def Cryptix.CertiAkita.Book.Sampled : Cryptix.CertiAkita.BookWire.Profile → Cryptix.CertiAkita.Book.Residual → Prop :=
fun p r =>
  Cryptix.CertiAkita.BookSparse.decodeLevel? p.nv r.equation.index r.equation.stage.prepared.tape = some r.challenges ∧
    Cryptix.CertiAkita.Book.Sample p r.equation r.challenges
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Sampled

/--
info: structure Cryptix.CertiAkita.Book.Closed (p : Cryptix.CertiAkita.BookWire.Profile)
  (es : List Cryptix.CertiAkita.Book.Equation) (setup : Array Cryptix.CertiAkita.Fp128.F)
  (prefixKey : Cryptix.CertiAkita.BookOracle.Setup) : Prop
number of parameters: 4
fields:
  Cryptix.CertiAkita.Book.Closed.setupSource : Cryptix.CertiAkita.BookSetup.Receipt p setup
  Cryptix.CertiAkita.Book.Closed.prefixSource : Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed =
      some prefixKey
  Cryptix.CertiAkita.Book.Closed.shared : setup.extract 0 65536 = prefixKey.toArray
  Cryptix.CertiAkita.Book.Closed.length : es.length = (Cryptix.CertiAkita.BookOracle.shapes p).size
  Cryptix.CertiAkita.Book.Closed.evaluations : ∀ x ∈ es.zipIdx,
      x.1.index = x.2 ∧ ∃ plan cs weights, Cryptix.CertiAkita.BookScan.Evaluated p setup prefixKey x.1 plan cs weights
constructor:
  Cryptix.CertiAkita.Book.Closed.mk {p : Cryptix.CertiAkita.BookWire.Profile}
    {es : List Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F}
    {prefixKey : Cryptix.CertiAkita.BookOracle.Setup} (setupSource : Cryptix.CertiAkita.BookSetup.Receipt p setup)
    (prefixSource : Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some prefixKey)
    (shared : setup.extract 0 65536 = prefixKey.toArray)
    (length : es.length = (Cryptix.CertiAkita.BookOracle.shapes p).size)
    (evaluations :
      ∀ x ∈ es.zipIdx,
        x.1.index = x.2 ∧
          ∃ plan cs weights, Cryptix.CertiAkita.BookScan.Evaluated p setup prefixKey x.1 plan cs weights) :
    Cryptix.CertiAkita.Book.Closed p es setup prefixKey
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Closed

/--
info: def Cryptix.CertiAkita.Book.Start : Cryptix.CertiAkita.WideAir.Frame →
  Cryptix.CertiAkita.Book.Obligations → Cryptix.CertiAkita.Book.Carry → Prop :=
fun f o x =>
  f.point? = some x.input.point ∧
    x.input.cm = f.group ∧
      x.input.value = f.value ∧
        Cryptix.CertiAkita.Book.start? o.profile f = some x.cursor.state ∧ x.cursor.frames = o.frame.messages.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Start

/--
info: def Cryptix.CertiAkita.Book.Finish : Cryptix.CertiAkita.Book.Obligations → Cryptix.CertiAkita.Book.Carry → Prop :=
fun o y =>
  ∃ e,
    o.equations.getLast? = some e ∧
      Cryptix.CertiAkita.Book.terminal? o.frame e y = some o.terminal ∧ o.terminal.input = e.next
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Finish

/--
info: structure Cryptix.CertiAkita.Book.Full (f : Cryptix.CertiAkita.WideAir.Frame)
  (o : Cryptix.CertiAkita.Book.Obligations) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.Book.Full.wire : Cryptix.CertiAkita.BookTerminal.Wire f o
  Cryptix.CertiAkita.Book.Full.order : List.map Cryptix.CertiAkita.Book.Equation.index o.equations =
      List.range (Cryptix.CertiAkita.Book.formats o.profile).size
  Cryptix.CertiAkita.Book.Full.chain : ∃ x y,
      Cryptix.CertiAkita.Book.Start f o x ∧
        Cryptix.CertiAkita.Book.History o.profile (List.range (Cryptix.CertiAkita.Book.formats o.profile).size) x
            o.equations y ∧
          Cryptix.CertiAkita.Book.Finish o y
constructor:
  Cryptix.CertiAkita.Book.Full.mk {f : Cryptix.CertiAkita.WideAir.Frame} {o : Cryptix.CertiAkita.Book.Obligations}
    (wire : Cryptix.CertiAkita.BookTerminal.Wire f o)
    (order :
      List.map Cryptix.CertiAkita.Book.Equation.index o.equations =
        List.range (Cryptix.CertiAkita.Book.formats o.profile).size)
    (chain :
      ∃ x y,
        Cryptix.CertiAkita.Book.Start f o x ∧
          Cryptix.CertiAkita.Book.History o.profile (List.range (Cryptix.CertiAkita.Book.formats o.profile).size) x
              o.equations y ∧
            Cryptix.CertiAkita.Book.Finish o y) :
    Cryptix.CertiAkita.Book.Full f o
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Full

/--
info: structure Cryptix.CertiAkita.Book.Verified (f : Cryptix.CertiAkita.WideAir.Frame)
  (c : Cryptix.CertiAkita.Book.Checked) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.Book.Verified.replay : Cryptix.CertiAkita.Book.Full f c.transcript
  Cryptix.CertiAkita.Book.Verified.paired : List.map Cryptix.CertiAkita.Book.Residual.equation c.pending =
      c.transcript.equations
  Cryptix.CertiAkita.Book.Verified.sparse : ∀ r ∈ c.pending, Cryptix.CertiAkita.Book.Sampled c.transcript.profile r
  Cryptix.CertiAkita.Book.Verified.terminalDraw : Cryptix.CertiAkita.BookTerminal.Draw c.transcript.terminal c.terminal
  Cryptix.CertiAkita.Book.Verified.terminal : Cryptix.CertiAkita.BookTerminal.Receipt c.transcript.terminal c.terminal
      c.recovered
  Cryptix.CertiAkita.Book.Verified.matrix : ∃ setup prefixKey,
      Cryptix.CertiAkita.Book.Closed c.transcript.profile c.transcript.equations setup prefixKey
constructor:
  Cryptix.CertiAkita.Book.Verified.mk {f : Cryptix.CertiAkita.WideAir.Frame} {c : Cryptix.CertiAkita.Book.Checked}
    (replay : Cryptix.CertiAkita.Book.Full f c.transcript)
    (paired : List.map Cryptix.CertiAkita.Book.Residual.equation c.pending = c.transcript.equations)
    (sparse : ∀ r ∈ c.pending, Cryptix.CertiAkita.Book.Sampled c.transcript.profile r)
    (terminalDraw : Cryptix.CertiAkita.BookTerminal.Draw c.transcript.terminal c.terminal)
    (terminal : Cryptix.CertiAkita.BookTerminal.Receipt c.transcript.terminal c.terminal c.recovered)
    (matrix :
      ∃ setup prefixKey, Cryptix.CertiAkita.Book.Closed c.transcript.profile c.transcript.equations setup prefixKey) :
    Cryptix.CertiAkita.Book.Verified f c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Verified

/--
info: def Cryptix.CertiAkita.Book.FirstTrace : Cryptix.CertiAkita.BookWire.Profile →
  ℕ → Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.Book.First → Prop :=
fun p i c s =>
  ∃ fmt level,
    (Cryptix.CertiAkita.Book.formats p)[i]? = some fmt ∧
      (Cryptix.CertiAkita.BookSum.levels p.nv)[i]? = some level ∧
        Cryptix.CertiAkita.Book.setupLevel? fmt level.rounds c = some (s.prepared, s.digest) ∧
          ∃ t u,
            Cryptix.CertiAkita.Book.tree? level s.prepared.remaining = some (s.tree, t) ∧
              Cryptix.CertiAkita.BookSum.Stage1 p.nv i s.prepared.tau0 s.tree.products s.tree.leaf s.tree.image
                  s.tree.direct s.endpoint ∧
                Cryptix.CertiAkita.Book.binary? fmt t = some (s.binary, u) ∧
                  Cryptix.CertiAkita.Book.scalar? 1 u = some (s.mix, s.remaining)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.FirstTrace

/--
info: def Cryptix.CertiAkita.Book.BinaryTrace : Cryptix.CertiAkita.BookSum.Level →
  Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun level c x t => if level.cap = none then Cryptix.CertiAkita.Book.ScalarTrace 1 c x t else x = 0 ∧ c = t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.BinaryTrace

/--
info: def Cryptix.CertiAkita.Book.FirstReceipt : Cryptix.CertiAkita.BookWire.Profile →
  ℕ → Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.Book.First → Prop :=
fun p i c s =>
  Cryptix.CertiAkita.BookSum.Stage1 p.nv i s.prepared.tau0 s.tree.products s.tree.leaf s.tree.image s.tree.direct
      s.endpoint ∧
    ∃ fmt level t u,
      (Cryptix.CertiAkita.Book.formats p)[i]? = some fmt ∧
        (Cryptix.CertiAkita.BookSum.levels p.nv)[i]? = some level ∧
          (s.digest.isSome = true ↔ i + 1 = (Cryptix.CertiAkita.Book.formats p).size) ∧
            (level.packing = true ↔ i < 2) ∧
              Cryptix.CertiAkita.Book.setupLevel? fmt level.rounds c = some (s.prepared, s.digest) ∧
                Cryptix.CertiAkita.Book.SetupTrace fmt level.rounds c s.prepared s.digest ∧
                  Cryptix.CertiAkita.Book.tree? level s.prepared.remaining = some (s.tree, t) ∧
                    Cryptix.CertiAkita.Book.TreeTrace level s.prepared.tau0 s.prepared.remaining s.tree t s.endpoint ∧
                      Cryptix.CertiAkita.Book.TreeReceipt level s.prepared.tau0 s.prepared.remaining s.tree t
                          s.endpoint ∧
                        Cryptix.CertiAkita.Book.BinaryTrace level t s.binary u ∧
                          Cryptix.CertiAkita.Book.ScalarTrace 1 u s.mix s.remaining
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.FirstReceipt

/--
info: def Cryptix.CertiAkita.Book.FieldsTrace : ℕ →
  Cryptix.CertiAkita.Book.Cursor → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun n c xs t =>
  ∃ start stop,
    c.frames =
        { site := Cryptix.CertiAkita.Fp128.Wire.Site.fields n, offset := start, stop := stop,
            message := Cryptix.CertiAkita.Fp128.Wire.Message.fields xs } ::
          t.frames ∧
      xs.size = n ∧
        t.state =
          if n = 0 then c.state else Cryptix.CertiAkita.BookSponge.absorb c.state (Cryptix.CertiAkita.Book.encode xs)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.FieldsTrace

/--
info: def Cryptix.CertiAkita.Book.ValueTrace : Cryptix.CertiAkita.Book.Cursor →
  Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun c x t => ∃ xs, Cryptix.CertiAkita.Book.FieldsTrace 1 c xs t ∧ xs[0]? = some x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.ValueTrace

/--
info: def Cryptix.CertiAkita.Book.FoldTrace : Cryptix.CertiAkita.Book.Cursor → ℕ → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun c v t =>
  ∃ start stop,
    c.frames =
        { site := Cryptix.CertiAkita.Fp128.Wire.Site.fold, offset := start, stop := stop,
            message := Cryptix.CertiAkita.Fp128.Wire.Message.nonce v } ::
          t.frames ∧
      v < 2 ^ 12 ∧ t.state = Cryptix.CertiAkita.BookSponge.absorb c.state (Cryptix.CertiAkita.Fp128.le 8 v)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.FoldTrace

/--
info: def Cryptix.CertiAkita.Book.DigestTrace : Cryptix.CertiAkita.Book.Cursor →
  ByteArray → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun c digest t =>
  ∃ start stop,
    c.frames =
        { site := Cryptix.CertiAkita.Fp128.Wire.Site.digest, offset := start, stop := stop,
            message := Cryptix.CertiAkita.Fp128.Wire.Message.digest digest } ::
          t.frames ∧
      digest.size = 32 ∧ t.state = Cryptix.CertiAkita.BookSponge.absorb c.state digest
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.DigestTrace

/--
info: def Cryptix.CertiAkita.Book.LevelDigestTrace : Cryptix.CertiAkita.Book.Format →
  Cryptix.CertiAkita.Book.Cursor → Option ByteArray → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun fmt c digest t =>
  if fmt.nextWidth = 1280 then ∃ d, digest = some d ∧ Cryptix.CertiAkita.Book.DigestTrace c d t
  else digest = none ∧ c = t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.LevelDigestTrace

/--
info: def Cryptix.CertiAkita.Book.ProductTrace : ℕ →
  List ℕ →
    Cryptix.CertiAkita.BookSum.State →
      Cryptix.CertiAkita.Book.Cursor →
        List Cryptix.CertiAkita.BookSum.Product →
          Cryptix.CertiAkita.BookSum.State → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun n x x_1 x_2 x_3 x_4 x_5 =>
  List.brecOn (motive := fun x =>
    Cryptix.CertiAkita.BookSum.State →
      Cryptix.CertiAkita.Book.Cursor →
        List Cryptix.CertiAkita.BookSum.Product →
          Cryptix.CertiAkita.BookSum.State → Cryptix.CertiAkita.Book.Cursor → Prop)
    x (Cryptix.CertiAkita.Book.ProductTrace._f n) x_1 x_2 x_3 x_4 x_5
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.ProductTrace

/--
info: def Cryptix.CertiAkita.Book.ProductReceipt : ℕ →
  List ℕ →
    Cryptix.CertiAkita.BookSum.State →
      Cryptix.CertiAkita.Book.Cursor →
        List Cryptix.CertiAkita.BookSum.Product →
          Cryptix.CertiAkita.BookSum.State → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun n x x_1 x_2 x_3 x_4 x_5 =>
  List.brecOn (motive := fun x =>
    Cryptix.CertiAkita.BookSum.State →
      Cryptix.CertiAkita.Book.Cursor →
        List Cryptix.CertiAkita.BookSum.Product →
          Cryptix.CertiAkita.BookSum.State → Cryptix.CertiAkita.Book.Cursor → Prop)
    x (Cryptix.CertiAkita.Book.ProductReceipt._f n) x_1 x_2 x_3 x_4 x_5
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.ProductReceipt

/--
info: def Cryptix.CertiAkita.Book.LeafReceipt : Cryptix.CertiAkita.BookSum.Level →
  Cryptix.CertiAkita.BookSum.State →
    Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.Book.Tree → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun level st c tree t =>
  match level.cap with
  | none =>
    ∃ r,
      Cryptix.CertiAkita.Book.Received level.rounds 4 3 st.claim c r ∧
        tree.leaf = r.pass ∧ Cryptix.CertiAkita.Book.ValueTrace r.remaining tree.image t ∧ tree.direct = none
  | some val =>
    ∃ square u subclaims v merge w r vs x y eta,
      Cryptix.CertiAkita.Book.ValueTrace c square u ∧
        Cryptix.CertiAkita.Book.FieldsTrace 0 u subclaims v ∧
          Cryptix.CertiAkita.Book.ScalarTrace 1 v merge w ∧
            Cryptix.CertiAkita.Book.Received level.rounds 5 3 (st.claim + merge * square) w r ∧
              tree.leaf = r.pass ∧
                Cryptix.CertiAkita.Book.FieldsTrace 1 r.remaining vs x ∧
                  Cryptix.CertiAkita.Book.ValueTrace x tree.image y ∧
                    Cryptix.CertiAkita.Book.ScalarTrace 1 y eta t ∧
                      tree.direct =
                        some { square := ↑square, subclaims := subclaims, virtuals := vs, merge := merge, eta := eta }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.LeafReceipt

/--
info: def Cryptix.CertiAkita.Book.TreeReceipt : Cryptix.CertiAkita.BookSum.Level →
  Array Cryptix.CertiAkita.Fp128.F →
    Cryptix.CertiAkita.Book.Cursor →
      Cryptix.CertiAkita.Book.Tree → Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.BookSum.Endpoint → Prop :=
fun level tau0 c tree t endpoint =>
  ∃ ar tau st d,
    Cryptix.CertiAkita.BookSum.arities? level.basis = some ar ∧
      Cryptix.CertiAkita.BookSum.point? level.lowBits tau0 = some tau ∧
        Cryptix.CertiAkita.Book.ProductReceipt level.rounds ar { tau := tau, claim := 0, weights := [1] } c
            tree.products.toList st d ∧
          Cryptix.CertiAkita.BookSum.Prefix level tau0 tree.products st ∧
            Cryptix.CertiAkita.Book.LeafReceipt level st d tree t ∧
              Cryptix.CertiAkita.BookSum.Finish level st tree.leaf tree.image tree.direct endpoint
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.TreeReceipt

/--
info: inductive Cryptix.CertiAkita.Book.Receipt : ℕ →
  ℕ →
    Cryptix.CertiAkita.Book.Cursor →
      List (Array Cryptix.CertiAkita.Fp128.F) → List Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Book.Cursor → Prop
number of parameters: 2
constructors:
Cryptix.CertiAkita.Book.Receipt.nil : ∀ {degree bits : ℕ} (c : Cryptix.CertiAkita.Book.Cursor),
  Cryptix.CertiAkita.Book.Receipt degree bits c [] [] c
Cryptix.CertiAkita.Book.Receipt.cons : ∀ {degree bits : ℕ} {c u v t : Cryptix.CertiAkita.Book.Cursor}
  {body : Array Cryptix.CertiAkita.Fp128.F} {r : Cryptix.CertiAkita.Fp128.F}
  {bs : List (Array Cryptix.CertiAkita.Fp128.F)} {rs : List Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.Book.FieldsTrace degree c body u →
    Cryptix.CertiAkita.Book.ScalarTrace bits u r v →
      Cryptix.CertiAkita.Book.Receipt degree bits v bs rs t →
        Cryptix.CertiAkita.Book.Receipt degree bits c (body :: bs) (r :: rs) t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Receipt

/--
info: def Cryptix.CertiAkita.Book.Received : ℕ →
  ℕ → ℕ → Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.Book.Rounds → Prop :=
fun n degree bits claim c r =>
  r.bodies.size = n ∧
    r.challenges.size = n ∧
      Cryptix.CertiAkita.Book.Receipt degree bits (c.feed (Cryptix.CertiAkita.Fp128.le 16 ↑claim)) r.bodies.toList
        r.challenges.toList r.remaining
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.Received

/--
info: @[reducible] def Cryptix.CertiAkita.Book.RoundState : Type :=
Cryptix.CertiAkita.Book.Cursor × Array (Array Cryptix.CertiAkita.Fp128.F) × Array Cryptix.CertiAkita.Fp128.F
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.RoundState

/--
info: def Cryptix.CertiAkita.Book.receiveStep : ℕ →
  ℕ → ℕ → Cryptix.CertiAkita.Book.RoundState → Option (ForInStep Cryptix.CertiAkita.Book.RoundState) :=
fun degree bits x s => do
  let __x ← Cryptix.CertiAkita.Book.fields? degree s.1
  match __x with
    | (body, next) => do
      let __x ← Cryptix.CertiAkita.Book.scalar? bits next
      match __x with
        | (r, next) => pure (ForInStep.yield (next, s.2.1.push body, s.2.2.push r))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.receiveStep

/--
info: def Cryptix.CertiAkita.Book.SetupTrace : Cryptix.CertiAkita.Book.Format →
  ℕ → Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.Book.Setup → Option ByteArray → Prop :=
fun fmt n c s digest =>
  ∃ a b ready d e f g h,
    Cryptix.CertiAkita.Book.FieldsTrace fmt.hWidth c s.payload a ∧
      Cryptix.CertiAkita.Book.FoldTrace a s.responseNonce b ∧
        Cryptix.CertiAkita.Book.WorkTrace fmt.foldBits b ready ∧
          Cryptix.CertiAkita.BookSponge.squeeze ready.state fmt.tapeBytes = (s.tape, d.state) ∧
            ready.frames = d.frames ∧
              Cryptix.CertiAkita.Book.FieldsTrace fmt.nextWidth d s.nextWitness e ∧
                Cryptix.CertiAkita.Book.LevelDigestTrace fmt e digest f ∧
                  Cryptix.CertiAkita.Book.ScalarTrace fmt.mixBits f s.alpha g ∧
                    Cryptix.CertiAkita.Book.DrawTrace 5 n g s.tau0 h ∧
                      Cryptix.CertiAkita.Book.DrawTrace fmt.tau1Bits fmt.rowBits h s.tau1 s.remaining
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.SetupTrace

/--
info: def Cryptix.CertiAkita.Book.LeafTrace : Cryptix.CertiAkita.BookSum.Level →
  Cryptix.CertiAkita.BookSum.State →
    Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.Book.Tree → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun level st c tree t =>
  match level.cap with
  | none =>
    ∃ r,
      Cryptix.CertiAkita.Book.receive? level.rounds 4 3 st.claim c = some r ∧
        tree.leaf = r.pass ∧ Cryptix.CertiAkita.Book.value? r.remaining = some (tree.image, t) ∧ tree.direct = none
  | some val =>
    ∃ square u subclaims v merge w r vs x y eta,
      Cryptix.CertiAkita.Book.value? c = some (square, u) ∧
        Cryptix.CertiAkita.Book.fields? 0 u = some (subclaims, v) ∧
          Cryptix.CertiAkita.Book.scalar? 1 v = some (merge, w) ∧
            Cryptix.CertiAkita.Book.receive? level.rounds 5 3 (st.claim + merge * square) w = some r ∧
              tree.leaf = r.pass ∧
                Cryptix.CertiAkita.Book.fields? 1 r.remaining = some (vs, x) ∧
                  Cryptix.CertiAkita.Book.value? x = some (tree.image, y) ∧
                    Cryptix.CertiAkita.Book.scalar? 1 y = some (eta, t) ∧
                      tree.direct =
                        some { square := ↑square, subclaims := subclaims, virtuals := vs, merge := merge, eta := eta }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.LeafTrace

/--
info: def Cryptix.CertiAkita.Book.TreeTrace : Cryptix.CertiAkita.BookSum.Level →
  Array Cryptix.CertiAkita.Fp128.F →
    Cryptix.CertiAkita.Book.Cursor →
      Cryptix.CertiAkita.Book.Tree → Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.BookSum.Endpoint → Prop :=
fun level tau0 c tree t endpoint =>
  ∃ ar tau st d,
    Cryptix.CertiAkita.BookSum.arities? level.basis = some ar ∧
      Cryptix.CertiAkita.BookSum.point? level.lowBits tau0 = some tau ∧
        Cryptix.CertiAkita.Book.ProductTrace level.rounds ar { tau := tau, claim := 0, weights := [1] } c
            tree.products.toList st d ∧
          Cryptix.CertiAkita.BookSum.Prefix level tau0 tree.products st ∧
            Cryptix.CertiAkita.Book.LeafTrace level st d tree t ∧
              Cryptix.CertiAkita.BookSum.Finish level st tree.leaf tree.image tree.direct endpoint
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.TreeTrace

/--
info: def Cryptix.CertiAkita.Book.GrindTrace : ℕ →
  ℕ → Cryptix.CertiAkita.BookSponge.State → Cryptix.CertiAkita.BookSponge.State → Prop :=
fun bits v s t =>
  have check :=
    Cryptix.CertiAkita.BookSponge.squeeze (Cryptix.CertiAkita.BookSponge.absorb s (Cryptix.CertiAkita.Fp128.le 8 v)) 8;
  bits ≤ Cryptix.CertiAkita.BookSponge.maxWorkBits ∧
    v < 2 ^ (bits + 7) ∧ (Cryptix.CertiBlake2b.word64 check.1 0).toNat % 2 ^ bits = 0 ∧ check.2 = t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.GrindTrace

/--
info: def Cryptix.CertiAkita.Book.WorkTrace : ℕ → Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun bits c t =>
  if bits = 0 then c = t
  else
    ∃ v start stop,
      c.frames =
          { site := Cryptix.CertiAkita.Fp128.Wire.Site.work bits, offset := start, stop := stop,
              message := Cryptix.CertiAkita.Fp128.Wire.Message.nonce v } ::
            t.frames ∧
        Cryptix.CertiAkita.Book.GrindTrace bits v c.state t.state
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.WorkTrace

/--
info: def Cryptix.CertiAkita.Book.DrawTrace : ℕ →
  ℕ → Cryptix.CertiAkita.Book.Cursor → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun bits n c xs t =>
  ∃ ready,
    Cryptix.CertiAkita.Book.WorkTrace bits c ready ∧
      Cryptix.CertiAkita.BookSponge.draws? ready.state n = some (xs, t.state) ∧ ready.frames = t.frames
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.DrawTrace

/--
info: def Cryptix.CertiAkita.Book.ScalarTrace : ℕ →
  Cryptix.CertiAkita.Book.Cursor → Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun bits c x t => ∃ xs, Cryptix.CertiAkita.Book.DrawTrace bits 1 c xs t ∧ xs[0]? = some x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.ScalarTrace

/--
info: structure Cryptix.CertiAkita.Book.SecondFacts (p : Cryptix.CertiAkita.BookWire.Profile)
  (e : Cryptix.CertiAkita.Book.Equation) (out : Cryptix.CertiAkita.Book.Cursor) (l : Cryptix.CertiAkita.BookSum.Level)
  (g : Cryptix.CertiAkita.BookRhs.Layout) (after : Cryptix.CertiAkita.Book.Cursor) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.Book.SecondFacts.level : (Cryptix.CertiAkita.BookSum.levels p.nv)[e.index]? = some l
  Cryptix.CertiAkita.Book.SecondFacts.layout : (Cryptix.CertiAkita.BookRhs.layouts p)[e.index]? = some g
  Cryptix.CertiAkita.Book.SecondFacts.commitment : e.input.cm.size = g.cmRows * g.width
  Cryptix.CertiAkita.Book.SecondFacts.payload : e.stage.prepared.payload.size = g.width
  Cryptix.CertiAkita.Book.SecondFacts.rowPoint : e.stage.prepared.tau1.size = g.rowBits
  Cryptix.CertiAkita.Book.SecondFacts.rhs : Cryptix.CertiAkita.BookRhs.Realizes g e.input.cm e.stage.prepared.payload
      e.input.value e.stage.prepared.alpha e.stage.prepared.tau1 e.claims
  Cryptix.CertiAkita.Book.SecondFacts.transcript : Cryptix.CertiAkita.Book.receive? l.rounds 3 2
        (Cryptix.CertiAkita.Book.linear e.claims e.stage) e.stage.remaining =
      some { bodies := e.body.bodies, challenges := e.body.challenges, remaining := after }
  Cryptix.CertiAkita.Book.SecondFacts.accepted : Cryptix.CertiAkita.BookSum.Accepted l.rounds 3
      (Cryptix.CertiAkita.Book.linear e.claims e.stage) none e.body.bodies e.body.challenges e.target
  Cryptix.CertiAkita.Book.SecondFacts.witness : Cryptix.CertiAkita.Book.value? after = some (e.witness, out)
constructor:
  Cryptix.CertiAkita.Book.SecondFacts.mk {p : Cryptix.CertiAkita.BookWire.Profile}
    {e : Cryptix.CertiAkita.Book.Equation} {out : Cryptix.CertiAkita.Book.Cursor} {l : Cryptix.CertiAkita.BookSum.Level}
    {g : Cryptix.CertiAkita.BookRhs.Layout} {after : Cryptix.CertiAkita.Book.Cursor}
    (level : (Cryptix.CertiAkita.BookSum.levels p.nv)[e.index]? = some l)
    (layout : (Cryptix.CertiAkita.BookRhs.layouts p)[e.index]? = some g)
    (commitment : e.input.cm.size = g.cmRows * g.width) (payload : e.stage.prepared.payload.size = g.width)
    (rowPoint : e.stage.prepared.tau1.size = g.rowBits)
    (rhs :
      Cryptix.CertiAkita.BookRhs.Realizes g e.input.cm e.stage.prepared.payload e.input.value e.stage.prepared.alpha
        e.stage.prepared.tau1 e.claims)
    (transcript :
      Cryptix.CertiAkita.Book.receive? l.rounds 3 2 (Cryptix.CertiAkita.Book.linear e.claims e.stage)
          e.stage.remaining =
        some { bodies := e.body.bodies, challenges := e.body.challenges, remaining := after })
    (accepted :
      Cryptix.CertiAkita.BookSum.Accepted l.rounds 3 (Cryptix.CertiAkita.Book.linear e.claims e.stage) none
        e.body.bodies e.body.challenges e.target)
    (witness : Cryptix.CertiAkita.Book.value? after = some (e.witness, out)) :
    Cryptix.CertiAkita.Book.SecondFacts p e out l g after
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.SecondFacts

/--
info: def Cryptix.CertiAkita.Book.SecondChecked : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.Book.Cursor → Prop :=
fun p e out => ∃ l g after, Cryptix.CertiAkita.Book.SecondFacts p e out l g after
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Book.SecondChecked

/--
info: Cryptix.CertiAkita.Book.checkpoint_iff : ∀ (pcs : Cryptix.CertiAkita.WideAir.Frame)
  (c : Cryptix.CertiAkita.Book.Checked),
  Cryptix.CertiAkita.Book.checkpoint? pcs = some c ↔
    Cryptix.CertiAkita.Book.replay? pcs = some c.transcript ∧
      Cryptix.CertiAkita.Book.resolveAll? c.transcript.profile c.transcript.equations = some c.pending ∧
        Cryptix.CertiAkita.BookTerminal.challenges? c.transcript.profile c.transcript.terminal = some c.terminal ∧
          Cryptix.CertiAkita.BookTerminal.checked? c.transcript.terminal c.terminal = some c.recovered
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.checkpoint_iff

/--
info: Cryptix.CertiAkita.Book.joint_iff : ∀ (H : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (ctx pcs air : ByteArray) (o : Cryptix.CertiAkita.WideAir.Obligations) (c : Cryptix.CertiAkita.Book.Checked),
  Cryptix.CertiAkita.Book.jointWith H x ctx pcs air = some (o, c) ↔
    Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air = some o ∧ Cryptix.CertiAkita.Book.checkpoint? o.pcs = some c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.joint_iff

/--
info: Cryptix.CertiAkita.Book.format_count : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  (Cryptix.CertiAkita.Book.formats p).size = (Cryptix.CertiAkita.BookSum.levels p.nv).size ∧
    (Cryptix.CertiAkita.Book.formats p).size + 1 = (Cryptix.CertiAkita.BookWire.levels p).length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.format_count

/--
info: @Cryptix.CertiAkita.Book.opened : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {o : Cryptix.CertiAkita.WideAir.Frame}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed} {c : Cryptix.CertiAkita.Book.Cursor},
  Cryptix.CertiAkita.Book.open? p o = some (f, c) →
    Cryptix.CertiAkita.Book.start? p o = some c.state ∧
      Cryptix.CertiAkita.BookWire.Valid (Cryptix.CertiAkita.BookWire.sites p) o.proof f ∧ c.frames = f.messages.toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.opened

/--
info: Cryptix.CertiAkita.Book.verifyFrame_iff : ∀ (f : Cryptix.CertiAkita.WideAir.Frame)
  (c : Cryptix.CertiAkita.Book.Checked),
  Cryptix.CertiAkita.Book.verifyFrame? f = some c ↔
    Cryptix.CertiAkita.Book.checkpoint? f = some c ∧ Cryptix.CertiAkita.Book.close c = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.verifyFrame_iff

/--
info: Cryptix.CertiAkita.Book.reduce_iff : ∀ (H : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (ctx pcs air : ByteArray) (o : Cryptix.CertiAkita.WideAir.Obligations),
  Cryptix.CertiAkita.Book.reduceWith H x ctx pcs air = some o ↔
    Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air = some o ∧
      ∃ c, Cryptix.CertiAkita.Book.verifyFrame? o.pcs = some c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.reduce_iff

/--
info: Cryptix.CertiAkita.Book.verifyOpening_iff : ∀ (x : Cryptix.CertiAkita.WideAir.Public) (ctx pcs : ByteArray),
  Cryptix.CertiAkita.Book.verifyOpening x ctx pcs = true ↔
    ∃ s p c,
      Cryptix.CertiAkita.WideAir.shape? x ctx = some s ∧
        Cryptix.CertiAkita.WideAir.readFrame? s ctx pcs = some p ∧ Cryptix.CertiAkita.Book.verifyFrame? p = some c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.verifyOpening_iff

/--
info: @Cryptix.CertiAkita.Book.opened_same : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {ctx pcs air : ByteArray} {o : Cryptix.CertiAkita.WideAir.Obligations},
  Cryptix.CertiAkita.Book.reduceWith H x ctx pcs air = some o → Cryptix.CertiAkita.Book.verifyOpening x ctx pcs = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.opened_same

/--
info: @Cryptix.CertiAkita.BookWire.parse_iff : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.parse p bs = some f ↔
    Cryptix.CertiAkita.BookWire.Valid (Cryptix.CertiAkita.BookWire.sites p) bs f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.parse_iff

/--
info: @Cryptix.CertiAkita.BookWire.parse_valid : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.parse p bs = some f →
    Cryptix.CertiAkita.BookWire.Valid (Cryptix.CertiAkita.BookWire.sites p) bs f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.parse_valid

/--
info: @Cryptix.CertiAkita.BookWire.parseNv_iff : ∀ {bs : ByteArray} {f : Cryptix.CertiAkita.Fp128.Wire.Framed} (n : ℕ),
  Cryptix.CertiAkita.BookWire.parseNv n bs = some f ↔
    ∃ q, n = q.nv ∧ Cryptix.CertiAkita.BookWire.Valid (Cryptix.CertiAkita.BookWire.sites q) bs f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.parseNv_iff

/--
info: @Cryptix.CertiAkita.BookWire.checkNv_iff : ∀ {bs : ByteArray} (n : ℕ),
  Cryptix.CertiAkita.BookWire.checkNv n bs = true ↔
    ∃ out q, n = q.nv ∧ Cryptix.CertiAkita.BookWire.Valid (Cryptix.CertiAkita.BookWire.sites q) bs out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.checkNv_iff

/--
info: @Cryptix.CertiAkita.BookWire.parse_counts : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.parse p bs = some f →
    f.messages.size = Cryptix.CertiAkita.BookWire.frameCount p ∧
      f.coordinates.size = 256 * 64 ∧
        f.response.size ≤ 24576 ∧ Cryptix.CertiAkita.Rice.normSq f.coordinates ≤ 1668080247
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.parse_counts

/--
info: @Cryptix.CertiAkita.BookWire.check_iff : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {bs : ByteArray},
  Cryptix.CertiAkita.BookWire.check p bs = true ↔
    ∃ out,
      Cryptix.CertiAkita.BookWire.Valid (Cryptix.CertiAkita.BookWire.sites p) bs out ∧
        bs =
            Cryptix.CertiAkita.BookWire.encodeMessages
                (List.map Cryptix.CertiAkita.Fp128.Wire.Frame.message out.messages.toList) ++
              (Cryptix.CertiAkita.Fp128.le 4 out.response.size ++ out.response) ∧
          Cryptix.CertiAkita.Rice.Valid out.response out.coordinates
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.check_iff

/--
info: @Cryptix.CertiAkita.BookWire.canonical : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed} {bs' : ByteArray} {g : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.parse p bs = some f →
    Cryptix.CertiAkita.BookWire.parse p bs' = some g →
      List.map Cryptix.CertiAkita.Fp128.Wire.Frame.message f.messages.toList =
          List.map Cryptix.CertiAkita.Fp128.Wire.Frame.message g.messages.toList →
        f.coordinates = g.coordinates → bs = bs'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.canonical

/--
info: @Cryptix.CertiAkita.BookWire.parseSites_valid : ∀ {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.parseSites ss bs = some f → Cryptix.CertiAkita.BookWire.Valid ss bs f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.parseSites_valid

/--
info: @Cryptix.CertiAkita.BookWire.Valid.parse : ∀ {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.Valid ss bs f → Cryptix.CertiAkita.BookWire.parseSites ss bs = some f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Valid.parse

/--
info: @Cryptix.CertiAkita.BookWire.parseSites_iff : ∀ {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.parseSites ss bs = some f ↔ Cryptix.CertiAkita.BookWire.Valid ss bs f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.parseSites_iff

/--
info: @Cryptix.CertiAkita.BookWire.Valid.terminal : ∀ {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.Valid ss bs f → Cryptix.CertiAkita.Rice.Valid f.response f.coordinates
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Valid.terminal

/--
info: @Cryptix.CertiAkita.BookWire.Valid.length_fits : ∀ {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed}, Cryptix.CertiAkita.BookWire.Valid ss bs f → f.response.size < 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Valid.length_fits

/--
info: @Cryptix.CertiAkita.BookWire.Valid.count : ∀ {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed}, Cryptix.CertiAkita.BookWire.Valid ss bs f → f.messages.size = ss.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Valid.count

/--
info: @Cryptix.CertiAkita.BookWire.Valid.encoded : ∀ {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.Valid ss bs f →
    bs =
      Cryptix.CertiAkita.BookWire.encodeMessages
          (List.map Cryptix.CertiAkita.Fp128.Wire.Frame.message f.messages.toList) ++
        (Cryptix.CertiAkita.Fp128.le 4 f.response.size ++ f.response)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Valid.encoded

/--
info: @Cryptix.CertiAkita.BookWire.Valid.canonical : ∀ {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed} {bs' : ByteArray} {g : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.Valid ss bs f →
    Cryptix.CertiAkita.BookWire.Valid ss bs' g →
      List.map Cryptix.CertiAkita.Fp128.Wire.Frame.message f.messages.toList =
          List.map Cryptix.CertiAkita.Fp128.Wire.Frame.message g.messages.toList →
        f.coordinates = g.coordinates → bs = bs'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Valid.canonical

/--
info: @Cryptix.CertiAkita.BookWire.Prefix.scheduled : ∀ {bs : ByteArray} {i j : ℕ}
  {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {fs : List Cryptix.CertiAkita.Fp128.Wire.Frame},
  Cryptix.CertiAkita.BookWire.Prefix bs i ss fs j → List.map Cryptix.CertiAkita.Fp128.Wire.Frame.site fs = ss
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Prefix.scheduled

/--
info: @Cryptix.CertiAkita.BookWire.Prefix.count : ∀ {bs : ByteArray} {i j : ℕ} {ss : List Cryptix.CertiAkita.Fp128.Wire.Site}
  {fs : List Cryptix.CertiAkita.Fp128.Wire.Frame},
  Cryptix.CertiAkita.BookWire.Prefix bs i ss fs j → fs.length = ss.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Prefix.count

/--
info: @Cryptix.CertiAkita.BookWire.Prefix.shaped : ∀ {bs : ByteArray} {i j : ℕ} {ss : List Cryptix.CertiAkita.Fp128.Wire.Site}
  {fs : List Cryptix.CertiAkita.Fp128.Wire.Frame},
  Cryptix.CertiAkita.BookWire.Prefix bs i ss fs j →
    ∀ {f : Cryptix.CertiAkita.Fp128.Wire.Frame}, f ∈ fs → Cryptix.CertiAkita.BookWire.At bs f.offset f.site f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Prefix.shaped

/--
info: @Cryptix.CertiAkita.BookWire.Prefix.ordered : ∀ {bs : ByteArray} {i j : ℕ}
  {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {fs : List Cryptix.CertiAkita.Fp128.Wire.Frame},
  Cryptix.CertiAkita.BookWire.Prefix bs i ss fs j → i ≤ j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Prefix.ordered

/--
info: @Cryptix.CertiAkita.BookWire.Prefix.encoded : ∀ {bs : ByteArray} {i j : ℕ}
  {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {fs : List Cryptix.CertiAkita.Fp128.Wire.Frame},
  Cryptix.CertiAkita.BookWire.Prefix bs i ss fs j →
    bs.extract i j =
      Cryptix.CertiAkita.BookWire.encodeMessages (List.map Cryptix.CertiAkita.Fp128.Wire.Frame.message fs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Prefix.encoded

/--
info: @Cryptix.CertiAkita.BookWire.readPrefix_valid : ∀ {bs : ByteArray} {j : ℕ}
  {ss : List Cryptix.CertiAkita.Fp128.Wire.Site} {out : Array Cryptix.CertiAkita.Fp128.Wire.Frame},
  Cryptix.CertiAkita.BookWire.readPrefix ss bs = some (out, j) → Cryptix.CertiAkita.BookWire.Prefix bs 0 ss out.toList j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.readPrefix_valid

/--
info: @Cryptix.CertiAkita.BookWire.readPrefix_iff : ∀ {bs : ByteArray} {j : ℕ} {ss : List Cryptix.CertiAkita.Fp128.Wire.Site}
  {out : Array Cryptix.CertiAkita.Fp128.Wire.Frame},
  Cryptix.CertiAkita.BookWire.readPrefix ss bs = some (out, j) ↔ Cryptix.CertiAkita.BookWire.Prefix bs 0 ss out.toList j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.readPrefix_iff

/--
info: Cryptix.CertiAkita.BookWire.Profile.ofNv?_iff : ∀ (n : ℕ) (p : Cryptix.CertiAkita.BookWire.Profile),
  Cryptix.CertiAkita.BookWire.Profile.ofNv? n = some p ↔ n = p.nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.Profile.ofNv?_iff

/--
info: Cryptix.CertiAkita.BookWire.levels_length : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  List.map List.length (Cryptix.CertiAkita.BookWire.levels p) = Cryptix.CertiAkita.BookWire.levelCounts p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.levels_length

/--
info: Cryptix.CertiAkita.BookWire.sites_length : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  (Cryptix.CertiAkita.BookWire.sites p).length = Cryptix.CertiAkita.BookWire.frameCount p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.sites_length

/--
info: @Cryptix.CertiAkita.BookWire.TerminalSpec.extract : ∀ {f : Cryptix.CertiAkita.Fp128.Wire.Framed}
  {v : Cryptix.CertiAkita.BookWire.Terminal},
  Cryptix.CertiAkita.BookWire.TerminalSpec f v → Cryptix.CertiAkita.BookWire.terminal? f = some v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.TerminalSpec.extract

/--
info: @Cryptix.CertiAkita.BookWire.terminal_of_parse : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed},
  Cryptix.CertiAkita.BookWire.parse p bs = some f →
    ∃ v, Cryptix.CertiAkita.BookWire.terminal? f = some v ∧ Cryptix.CertiAkita.BookWire.TerminalSpec f v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.terminal_of_parse

/--
info: @Cryptix.CertiAkita.BookWire.terminal_spec : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {bs : ByteArray}
  {f : Cryptix.CertiAkita.Fp128.Wire.Framed} {v : Cryptix.CertiAkita.BookWire.Terminal},
  Cryptix.CertiAkita.BookWire.parse p bs = some f →
    Cryptix.CertiAkita.BookWire.terminal? f = some v → Cryptix.CertiAkita.BookWire.TerminalSpec f v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.terminal_spec

/--
info: @Cryptix.CertiAkita.BookWire.TerminalSpec.dimensions : ∀ {f : Cryptix.CertiAkita.Fp128.Wire.Framed}
  {v : Cryptix.CertiAkita.BookWire.Terminal},
  Cryptix.CertiAkita.BookWire.TerminalSpec f v →
    v.z.size = 256 * 64 ∧ v.z.size % 64 = 0 ∧ v.z.size + v.e.size + v.t.size = 17984 ∧ f.response.size ≤ 24576
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.TerminalSpec.dimensions

/--
info: @Cryptix.CertiAkita.BookWire.TerminalSpec.signed : ∀ {f : Cryptix.CertiAkita.Fp128.Wire.Framed}
  {v : Cryptix.CertiAkita.BookWire.Terminal},
  Cryptix.CertiAkita.BookWire.TerminalSpec f v → ∀ {x : ℤ}, x ∈ v.z → -32768 ≤ x ∧ x ≤ 32767
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.TerminalSpec.signed

/--
info: @Cryptix.CertiAkita.BookWire.TerminalSpec.norm : ∀ {f : Cryptix.CertiAkita.Fp128.Wire.Framed}
  {v : Cryptix.CertiAkita.BookWire.Terminal},
  Cryptix.CertiAkita.BookWire.TerminalSpec f v → (List.map (fun x => x.natAbs * x.natAbs) v.z.toList).sum ≤ 1668080247
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.TerminalSpec.norm

/--
info: @Cryptix.CertiAkita.BookWire.TerminalSpec.noOverflow : ∀ {f : Cryptix.CertiAkita.Fp128.Wire.Framed}
  {v : Cryptix.CertiAkita.BookWire.Terminal},
  Cryptix.CertiAkita.BookWire.TerminalSpec f v →
    (∀ x ∈ v.z, x.natAbs * x.natAbs < 2 ^ 128) ∧
      ∀ (n : ℕ), (List.map (fun x => x.natAbs * x.natAbs) (List.take n v.z.toList)).sum < 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookWire.TerminalSpec.noOverflow

/--
info: @Cryptix.CertiAkita.Book.transition : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {x y : Cryptix.CertiAkita.Book.Carry} {e : Cryptix.CertiAkita.Book.Equation},
  Cryptix.CertiAkita.Book.advance? p x i = some (e, y) → Cryptix.CertiAkita.Book.Transition p i x e y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.transition

/--
info: @Cryptix.CertiAkita.Book.history : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {x y : Cryptix.CertiAkita.Book.Carry}
  {is : List ℕ} {es : List Cryptix.CertiAkita.Book.Equation},
  Cryptix.CertiAkita.Book.loop? p is x = some (es, y) → Cryptix.CertiAkita.Book.History p is x es y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.history

/--
info: @Cryptix.CertiAkita.Book.History.order : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {x y : Cryptix.CertiAkita.Book.Carry} {is : List ℕ} {es : List Cryptix.CertiAkita.Book.Equation},
  Cryptix.CertiAkita.Book.History p is x es y → List.map Cryptix.CertiAkita.Book.Equation.index es = is
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.History.order

/--
info: @Cryptix.CertiAkita.Book.History.last : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {x y : Cryptix.CertiAkita.Book.Carry} {is : List ℕ} {es : List Cryptix.CertiAkita.Book.Equation}
  {e : Cryptix.CertiAkita.Book.Equation},
  Cryptix.CertiAkita.Book.History p is x es y → es.getLast? = some e → y.input = e.next
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.History.last

/--
info: @Cryptix.CertiAkita.Book.resolved : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {es : List Cryptix.CertiAkita.Book.Equation} {rs : List Cryptix.CertiAkita.Book.Residual},
  Cryptix.CertiAkita.Book.resolveAll? p es = some rs →
    List.map Cryptix.CertiAkita.Book.Residual.equation rs = es ∧ ∀ r ∈ rs, Cryptix.CertiAkita.Book.Sampled p r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.resolved

/--
info: @Cryptix.CertiAkita.Book.close_sound : ∀ {c : Cryptix.CertiAkita.Book.Checked},
  Cryptix.CertiAkita.Book.close c = true →
    ∃ setup prefixKey, Cryptix.CertiAkita.Book.Closed c.transcript.profile c.transcript.equations setup prefixKey
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.close_sound

/--
info: @Cryptix.CertiAkita.Book.full : ∀ {f : Cryptix.CertiAkita.WideAir.Frame} {o : Cryptix.CertiAkita.Book.Obligations},
  Cryptix.CertiAkita.Book.replay? f = some o → Cryptix.CertiAkita.Book.Full f o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.full

/--
info: @Cryptix.CertiAkita.Book.verified : ∀ {f : Cryptix.CertiAkita.WideAir.Frame} {c : Cryptix.CertiAkita.Book.Checked},
  Cryptix.CertiAkita.Book.verifyFrame? f = some c → Cryptix.CertiAkita.Book.Verified f c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.verified

/--
info: @Cryptix.CertiAkita.Book.opening : ∀ {x : Cryptix.CertiAkita.WideAir.Public} {ctx pcs : ByteArray},
  Cryptix.CertiAkita.Book.verifyOpening x ctx pcs = true →
    ∃ s f c,
      s.valid = true ∧
        Cryptix.CertiAkita.WideAir.context x s = ctx ∧
          Cryptix.CertiAkita.WideAir.readFrame? s ctx pcs = some f ∧ Cryptix.CertiAkita.Book.Verified f c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.opening

/--
info: @Cryptix.CertiAkita.Book.first_trace : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {c : Cryptix.CertiAkita.Book.Cursor} {s : Cryptix.CertiAkita.Book.First},
  Cryptix.CertiAkita.Book.first? p i c = some s → Cryptix.CertiAkita.Book.FirstTrace p i c s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.first_trace

/--
info: @Cryptix.CertiAkita.Book.FirstTrace.stage1 : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {c : Cryptix.CertiAkita.Book.Cursor} {s : Cryptix.CertiAkita.Book.First},
  Cryptix.CertiAkita.Book.FirstTrace p i c s →
    Cryptix.CertiAkita.BookSum.Stage1 p.nv i s.prepared.tau0 s.tree.products s.tree.leaf s.tree.image s.tree.direct
      s.endpoint
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.FirstTrace.stage1

/--
info: @Cryptix.CertiAkita.Book.first_stage1 : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {c : Cryptix.CertiAkita.Book.Cursor} {s : Cryptix.CertiAkita.Book.First},
  Cryptix.CertiAkita.Book.first? p i c = some s →
    Cryptix.CertiAkita.BookSum.Stage1 p.nv i s.prepared.tau0 s.tree.products s.tree.leaf s.tree.image s.tree.direct
      s.endpoint
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.first_stage1

/--
info: @Cryptix.CertiAkita.Book.first_shape : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {c : Cryptix.CertiAkita.Book.Cursor} {s : Cryptix.CertiAkita.Book.First} {level : Cryptix.CertiAkita.BookSum.Level},
  Cryptix.CertiAkita.Book.first? p i c = some s →
    (Cryptix.CertiAkita.BookSum.levels p.nv)[i]? = some level →
      s.prepared.tau0.size = level.rounds ∧
        s.tree.leaf.bodies.size = level.rounds ∧
          s.endpoint.point.size = level.rounds ∧
            s.endpoint.point = s.tree.leaf.challenges ∧
              s.endpoint.image = s.tree.image ∧ s.endpoint.physical.isSome = level.cap.isSome
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.first_shape

/--
info: @Cryptix.CertiAkita.Book.binary_trace : ∀ {fmt : Cryptix.CertiAkita.Book.Format}
  {level : Cryptix.CertiAkita.BookSum.Level} {c t : Cryptix.CertiAkita.Book.Cursor} {x : Cryptix.CertiAkita.Fp128.F},
  (fmt.hWidth = 16 ↔ level.cap = none) →
    Cryptix.CertiAkita.Book.binary? fmt c = some (x, t) → Cryptix.CertiAkita.Book.BinaryTrace level c x t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.binary_trace

/--
info: @Cryptix.CertiAkita.Book.first_receipt : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {c : Cryptix.CertiAkita.Book.Cursor} {s : Cryptix.CertiAkita.Book.First},
  Cryptix.CertiAkita.Book.first? p i c = some s → Cryptix.CertiAkita.Book.FirstReceipt p i c s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.first_receipt

/--
info: @Cryptix.CertiAkita.Book.fields_trace : ∀ {c t : Cryptix.CertiAkita.Book.Cursor} {n : ℕ}
  {xs : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.Book.fields? n c = some (xs, t) → Cryptix.CertiAkita.Book.FieldsTrace n c xs t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.fields_trace

/--
info: @Cryptix.CertiAkita.Book.value_trace : ∀ {c t : Cryptix.CertiAkita.Book.Cursor} {x : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.Book.value? c = some (x, t) → Cryptix.CertiAkita.Book.ValueTrace c x t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.value_trace

/--
info: @Cryptix.CertiAkita.Book.fold_trace : ∀ {c t : Cryptix.CertiAkita.Book.Cursor} {v : ℕ},
  Cryptix.CertiAkita.Book.fold? c = some (v, t) → Cryptix.CertiAkita.Book.FoldTrace c v t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.fold_trace

/--
info: @Cryptix.CertiAkita.Book.digest_trace : ∀ {c t : Cryptix.CertiAkita.Book.Cursor} {digest : ByteArray},
  Cryptix.CertiAkita.Book.digest? c = some (digest, t) → Cryptix.CertiAkita.Book.DigestTrace c digest t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.digest_trace

/--
info: @Cryptix.CertiAkita.Book.levelDigest_trace : ∀ {c t : Cryptix.CertiAkita.Book.Cursor}
  {fmt : Cryptix.CertiAkita.Book.Format} {digest : Option ByteArray},
  Cryptix.CertiAkita.Book.levelDigest? fmt c = some (digest, t) →
    Cryptix.CertiAkita.Book.LevelDigestTrace fmt c digest t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.levelDigest_trace

/--
info: @Cryptix.CertiAkita.Book.products_trace : ∀ {n : ℕ} {ar : List ℕ} {st out : Cryptix.CertiAkita.BookSum.State}
  {c t : Cryptix.CertiAkita.Book.Cursor} {nodes : Array Cryptix.CertiAkita.BookSum.Product}
  {claim : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.Book.products? n ar st.claim st.weights.length c = some (nodes, claim, t) →
    Cryptix.CertiAkita.BookSum.Walk n ar nodes.toList st out →
      claim = out.claim ∧ Cryptix.CertiAkita.Book.ProductTrace n ar st c nodes.toList out t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.products_trace

/--
info: @Cryptix.CertiAkita.Book.products_prefix : ∀ {ar : List ℕ} {out : Cryptix.CertiAkita.BookSum.State}
  {c t : Cryptix.CertiAkita.Book.Cursor} {nodes : Array Cryptix.CertiAkita.BookSum.Product}
  {claim : Cryptix.CertiAkita.Fp128.F} {level : Cryptix.CertiAkita.BookSum.Level}
  {tau0 : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.arities? level.basis = some ar →
    Cryptix.CertiAkita.Book.products? level.rounds ar 0 1 c = some (nodes, claim, t) →
      Cryptix.CertiAkita.BookSum.Prefix level tau0 nodes out →
        claim = out.claim ∧
          ∃ tau,
            Cryptix.CertiAkita.BookSum.point? level.lowBits tau0 = some tau ∧
              Cryptix.CertiAkita.Book.ProductTrace level.rounds ar { tau := tau, claim := 0, weights := [1] } c
                nodes.toList out t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.products_prefix

/--
info: @Cryptix.CertiAkita.Book.ProductTrace.receipt : ∀ {n : ℕ} {ar : List ℕ} {ps : List Cryptix.CertiAkita.BookSum.Product}
  {st out : Cryptix.CertiAkita.BookSum.State} {c t : Cryptix.CertiAkita.Book.Cursor},
  Cryptix.CertiAkita.Book.ProductTrace n ar st c ps out t → Cryptix.CertiAkita.Book.ProductReceipt n ar st c ps out t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.ProductTrace.receipt

/--
info: @Cryptix.CertiAkita.Book.LeafTrace.receipt : ∀ {level : Cryptix.CertiAkita.BookSum.Level}
  {st : Cryptix.CertiAkita.BookSum.State} {c t : Cryptix.CertiAkita.Book.Cursor} {tree : Cryptix.CertiAkita.Book.Tree},
  Cryptix.CertiAkita.Book.LeafTrace level st c tree t → Cryptix.CertiAkita.Book.LeafReceipt level st c tree t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.LeafTrace.receipt

/--
info: @Cryptix.CertiAkita.Book.TreeTrace.receipt : ∀ {level : Cryptix.CertiAkita.BookSum.Level}
  {c t : Cryptix.CertiAkita.Book.Cursor} {tree : Cryptix.CertiAkita.Book.Tree} {tau0 : Array Cryptix.CertiAkita.Fp128.F}
  {endpoint : Cryptix.CertiAkita.BookSum.Endpoint},
  Cryptix.CertiAkita.Book.TreeTrace level tau0 c tree t endpoint →
    Cryptix.CertiAkita.Book.TreeReceipt level tau0 c tree t endpoint
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.TreeTrace.receipt

/--
info: @Cryptix.CertiAkita.Book.receive_loop : ∀ {n degree bits : ℕ} {s t : Cryptix.CertiAkita.Book.RoundState},
  forIn [:n] s (Cryptix.CertiAkita.Book.receiveStep degree bits) = some t →
    ∃ bs rs,
      bs.length = n ∧
        rs.length = n ∧
          t.2.1.toList = s.2.1.toList ++ bs ∧
            t.2.2.toList = s.2.2.toList ++ rs ∧ Cryptix.CertiAkita.Book.Receipt degree bits s.1 bs rs t.1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.receive_loop

/--
info: @Cryptix.CertiAkita.Book.receive_trace : ∀ {n degree bits : ℕ} {claim : Cryptix.CertiAkita.Fp128.F}
  {c : Cryptix.CertiAkita.Book.Cursor} {r : Cryptix.CertiAkita.Book.Rounds},
  Cryptix.CertiAkita.Book.receive? n degree bits claim c = some r →
    Cryptix.CertiAkita.Book.Received n degree bits claim c r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.receive_trace

/--
info: Cryptix.CertiAkita.Book.formats_fit : ∀ (p : Cryptix.CertiAkita.BookWire.Profile)
  (i : Fin (Cryptix.CertiAkita.Book.formats p).size),
  have fmt := (Cryptix.CertiAkita.Book.formats p)[↑i];
  have level := (Cryptix.CertiAkita.BookSum.levels p.nv)[↑i];
  (fmt.hWidth = 16 ↔ level.cap = none) ∧
    (fmt.hWidth = 64 ↔ level.cap.isSome = true) ∧
      (fmt.nextWidth = 1280 ↔ ↑i + 1 = (Cryptix.CertiAkita.Book.formats p).size) ∧
        (level.packing = true ↔ ↑i < 2) ∧ 0 < fmt.foldBits ∧ 0 < fmt.mixBits ∧ 0 < fmt.tau1Bits ∧ 0 < level.rounds
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.formats_fit

/--
info: @Cryptix.CertiAkita.Book.selected_fit : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {fmt : Cryptix.CertiAkita.Book.Format} {level : Cryptix.CertiAkita.BookSum.Level},
  (Cryptix.CertiAkita.Book.formats p)[i]? = some fmt →
    (Cryptix.CertiAkita.BookSum.levels p.nv)[i]? = some level →
      (fmt.hWidth = 16 ↔ level.cap = none) ∧
        (fmt.hWidth = 64 ↔ level.cap.isSome = true) ∧
          (fmt.nextWidth = 1280 ↔ i + 1 = (Cryptix.CertiAkita.Book.formats p).size) ∧
            (level.packing = true ↔ i < 2) ∧ 0 < fmt.foldBits ∧ 0 < fmt.mixBits ∧ 0 < fmt.tau1Bits ∧ 0 < level.rounds
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.selected_fit

/--
info: @Cryptix.CertiAkita.Book.DrawTrace.size : ∀ {n : ℕ} {c t : Cryptix.CertiAkita.Book.Cursor} {bits : ℕ}
  {xs : Array Cryptix.CertiAkita.Fp128.F}, Cryptix.CertiAkita.Book.DrawTrace bits n c xs t → xs.size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.DrawTrace.size

/--
info: @Cryptix.CertiAkita.Book.setup_trace : ∀ {n : ℕ} {fmt : Cryptix.CertiAkita.Book.Format}
  {c : Cryptix.CertiAkita.Book.Cursor} {s : Cryptix.CertiAkita.Book.Setup} {digest : Option ByteArray},
  Cryptix.CertiAkita.Book.setupLevel? fmt n c = some (s, digest) → Cryptix.CertiAkita.Book.SetupTrace fmt n c s digest
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.setup_trace

/--
info: @Cryptix.CertiAkita.Book.SetupTrace.shape : ∀ {n : ℕ} {fmt : Cryptix.CertiAkita.Book.Format}
  {c : Cryptix.CertiAkita.Book.Cursor} {s : Cryptix.CertiAkita.Book.Setup} {digest : Option ByteArray},
  Cryptix.CertiAkita.Book.SetupTrace fmt n c s digest →
    s.payload.size = fmt.hWidth ∧
      s.responseNonce < 2 ^ 12 ∧
        s.nextWitness.size = fmt.nextWidth ∧
          (digest.isSome = true ↔ fmt.nextWidth = 1280) ∧ s.tau0.size = n ∧ s.tau1.size = fmt.rowBits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.SetupTrace.shape

/--
info: @Cryptix.CertiAkita.Book.tree_trace : ∀ {level : Cryptix.CertiAkita.BookSum.Level}
  {tau0 : Array Cryptix.CertiAkita.Fp128.F} {c t : Cryptix.CertiAkita.Book.Cursor} {tree : Cryptix.CertiAkita.Book.Tree}
  {endpoint : Cryptix.CertiAkita.BookSum.Endpoint},
  Cryptix.CertiAkita.Book.tree? level c = some (tree, t) →
    (∃ st,
        Cryptix.CertiAkita.BookSum.Prefix level tau0 tree.products st ∧
          Cryptix.CertiAkita.BookSum.Finish level st tree.leaf tree.image tree.direct endpoint) →
      Cryptix.CertiAkita.Book.TreeTrace level tau0 c tree t endpoint
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.tree_trace

/--
info: @Cryptix.CertiAkita.Book.FirstTrace.treeTrace : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {level : Cryptix.CertiAkita.BookSum.Level} {c : Cryptix.CertiAkita.Book.Cursor} {s : Cryptix.CertiAkita.Book.First},
  Cryptix.CertiAkita.Book.FirstTrace p i c s →
    (Cryptix.CertiAkita.BookSum.levels p.nv)[i]? = some level →
      ∃ t,
        Cryptix.CertiAkita.Book.TreeTrace level s.prepared.tau0 s.prepared.remaining s.tree t s.endpoint ∧
          ∃ fmt u,
            (Cryptix.CertiAkita.Book.formats p)[i]? = some fmt ∧
              Cryptix.CertiAkita.Book.binary? fmt t = some (s.binary, u) ∧
                Cryptix.CertiAkita.Book.scalar? 1 u = some (s.mix, s.remaining)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.FirstTrace.treeTrace

/--
info: @Cryptix.CertiAkita.Book.frame_guard : ∀ {A : Type} {cond : Prop} [inst : Decidable cond] {k : Unit → Option A} {x : A},
  guard cond >>= k = some x → cond ∧ k () = some x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.frame_guard

/--
info: @Cryptix.CertiAkita.Book.grind_trace : ∀ {bits v : ℕ} {s u : Cryptix.CertiAkita.BookSponge.State},
  bits ≠ 0 → Cryptix.CertiAkita.BookSponge.checkGrind? s bits v = some u → Cryptix.CertiAkita.Book.GrindTrace bits v s u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.grind_trace

/--
info: @Cryptix.CertiAkita.Book.work_trace : ∀ {bits : ℕ} {c t : Cryptix.CertiAkita.Book.Cursor},
  Cryptix.CertiAkita.Book.work? bits c = some t → Cryptix.CertiAkita.Book.WorkTrace bits c t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.work_trace

/--
info: @Cryptix.CertiAkita.Book.draw_trace : ∀ {bits n : ℕ} {c t : Cryptix.CertiAkita.Book.Cursor}
  {xs : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.Book.draw? bits n c = some (xs, t) → Cryptix.CertiAkita.Book.DrawTrace bits n c xs t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.draw_trace

/--
info: @Cryptix.CertiAkita.Book.scalar_trace : ∀ {bits : ℕ} {c t : Cryptix.CertiAkita.Book.Cursor}
  {x : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.Book.scalar? bits c = some (x, t) → Cryptix.CertiAkita.Book.ScalarTrace bits c x t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.scalar_trace

/--
info: @Cryptix.CertiAkita.Book.tape_trace : ∀ {bits n : ℕ} {c t : Cryptix.CertiAkita.Book.Cursor} {tape : ByteArray},
  Cryptix.CertiAkita.Book.challengeTape? bits n c = some (tape, t) →
    ∃ ready,
      Cryptix.CertiAkita.Book.WorkTrace bits c ready ∧
        Cryptix.CertiAkita.BookSponge.squeeze ready.state n = (tape, t.state) ∧ ready.frames = t.frames
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.tape_trace

/--
info: @Cryptix.CertiAkita.Book.level_iff : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {input : Cryptix.CertiAkita.Book.Claim} {c out : Cryptix.CertiAkita.Book.Cursor}
  {e : Cryptix.CertiAkita.Book.Equation},
  Cryptix.CertiAkita.Book.level? p i input c = some (e, out) ↔
    e.index = i ∧
      e.input = input ∧
        Cryptix.CertiAkita.Book.first? p i (if i = 0 then c else Cryptix.CertiAkita.Book.bind c input) = some e.stage ∧
          Cryptix.CertiAkita.Book.SecondChecked p e out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.level_iff

/--
info: @Cryptix.CertiAkita.Book.level_trace : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {input : Cryptix.CertiAkita.Book.Claim} {c out : Cryptix.CertiAkita.Book.Cursor}
  {e : Cryptix.CertiAkita.Book.Equation},
  Cryptix.CertiAkita.Book.level? p i input c = some (e, out) →
    e.index = i ∧
      e.input = input ∧
        Cryptix.CertiAkita.Book.FirstTrace p i (if i = 0 then c else Cryptix.CertiAkita.Book.bind c input) e.stage ∧
          Cryptix.CertiAkita.Book.SecondChecked p e out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.level_trace

/--
info: @Cryptix.CertiAkita.Book.level_stage1 : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {input : Cryptix.CertiAkita.Book.Claim} {c out : Cryptix.CertiAkita.Book.Cursor}
  {e : Cryptix.CertiAkita.Book.Equation},
  Cryptix.CertiAkita.Book.level? p i input c = some (e, out) →
    Cryptix.CertiAkita.BookSum.Stage1 p.nv i e.stage.prepared.tau0 e.stage.tree.products e.stage.tree.leaf
      e.stage.tree.image e.stage.tree.direct e.stage.endpoint
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.level_stage1

/--
info: @Cryptix.CertiAkita.Book.level_both : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {input : Cryptix.CertiAkita.Book.Claim} {c out : Cryptix.CertiAkita.Book.Cursor}
  {e : Cryptix.CertiAkita.Book.Equation},
  Cryptix.CertiAkita.Book.level? p i input c = some (e, out) →
    ∃ l,
      (Cryptix.CertiAkita.BookSum.levels p.nv)[i]? = some l ∧
        e.stage.endpoint.point.size = l.rounds ∧
          e.stage.endpoint.image = e.stage.tree.image ∧
            e.stage.endpoint.physical.isSome = l.cap.isSome ∧
              e.next.point.size = l.rounds ∧
                Cryptix.CertiAkita.BookSum.Accepted l.rounds 3 (Cryptix.CertiAkita.Book.linear e.claims e.stage) none
                  e.body.bodies e.body.challenges e.target
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.level_both

/--
info: @Cryptix.CertiAkita.Book.SecondFacts.start : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} {out : Cryptix.CertiAkita.Book.Cursor} {l : Cryptix.CertiAkita.BookSum.Level}
  {g : Cryptix.CertiAkita.BookRhs.Layout} {after : Cryptix.CertiAkita.Book.Cursor},
  Cryptix.CertiAkita.Book.SecondFacts p e out l g after →
    ∀ (pad : List (List Cryptix.CertiAkita.Fp128.F)),
      pad.length = g.first →
        (∀ r ∈ pad, ∀ x ∈ r, x = 0) →
          have setup := e.stage.prepared;
          have rows := pad ++ g.rows e.input.cm setup.payload;
          Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.Book.linear e.claims e.stage) =
            Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.mix *
                    Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.endpoint.image +
                  Cryptix.CertiAkita.BookRhs.interpolate setup.alpha setup.tau1 rows +
                Cryptix.CertiAkita.BookRhs.basis setup.tau1 rows.length *
                  Cryptix.CertiAkita.Fp128.Ext.scalar e.input.value +
              Cryptix.CertiAkita.Fp128.Ext.scalar (e.stage.endpoint.physical.getD 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.SecondFacts.start

/--
info: @Cryptix.CertiAkita.Book.SecondFacts.addresses : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} {out : Cryptix.CertiAkita.Book.Cursor} {l : Cryptix.CertiAkita.BookSum.Level}
  {g : Cryptix.CertiAkita.BookRhs.Layout} {after : Cryptix.CertiAkita.Book.Cursor},
  Cryptix.CertiAkita.Book.SecondFacts p e out l g after →
    g.scalarRow < 2 ^ e.stage.prepared.tau1.size ∧
      (∀ r ∈ g.rows e.input.cm e.stage.prepared.payload, r.length = g.width) ∧
        (g.rows e.input.cm e.stage.prepared.payload).flatten = e.input.cm.toList ++ e.stage.prepared.payload.toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.SecondFacts.addresses

/--
info: @Cryptix.CertiAkita.Book.second_iff : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {input : Cryptix.CertiAkita.Book.Claim} {s : Cryptix.CertiAkita.Book.First} {e : Cryptix.CertiAkita.Book.Equation}
  {out : Cryptix.CertiAkita.Book.Cursor},
  Cryptix.CertiAkita.Book.second? p i input s = some (e, out) ↔
    e.index = i ∧ e.input = input ∧ e.stage = s ∧ Cryptix.CertiAkita.Book.SecondChecked p e out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Book.second_iff

/--
info: 'Cryptix.CertiAkita.Book.checkpoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.checkpoint_iff

/--
info: 'Cryptix.CertiAkita.Book.joint_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.joint_iff

/--
info: 'Cryptix.CertiAkita.Book.format_count' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.format_count

/--
info: 'Cryptix.CertiAkita.Book.opened' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.opened

/--
info: 'Cryptix.CertiAkita.Book.verifyFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.verifyFrame_iff

/--
info: 'Cryptix.CertiAkita.Book.reduce_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.reduce_iff

/--
info: 'Cryptix.CertiAkita.Book.verifyOpening_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.verifyOpening_iff

/--
info: 'Cryptix.CertiAkita.Book.opened_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.opened_same

/--
info: 'Cryptix.CertiAkita.BookWire.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.parse_iff

/--
info: 'Cryptix.CertiAkita.BookWire.parse_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.parse_valid

/--
info: 'Cryptix.CertiAkita.BookWire.parseNv_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.parseNv_iff

/--
info: 'Cryptix.CertiAkita.BookWire.checkNv_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.checkNv_iff

/--
info: 'Cryptix.CertiAkita.BookWire.parse_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.parse_counts

/--
info: 'Cryptix.CertiAkita.BookWire.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.check_iff

/--
info: 'Cryptix.CertiAkita.BookWire.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.canonical

/--
info: 'Cryptix.CertiAkita.BookWire.parseSites_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.parseSites_valid

/--
info: 'Cryptix.CertiAkita.BookWire.Valid.parse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Valid.parse

/--
info: 'Cryptix.CertiAkita.BookWire.parseSites_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.parseSites_iff

/--
info: 'Cryptix.CertiAkita.BookWire.Valid.terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Valid.terminal

/--
info: 'Cryptix.CertiAkita.BookWire.Valid.length_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Valid.length_fits

/--
info: 'Cryptix.CertiAkita.BookWire.Valid.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Valid.count

/--
info: 'Cryptix.CertiAkita.BookWire.Valid.encoded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Valid.encoded

/--
info: 'Cryptix.CertiAkita.BookWire.Valid.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Valid.canonical

/--
info: 'Cryptix.CertiAkita.BookWire.Prefix.scheduled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Prefix.scheduled

/--
info: 'Cryptix.CertiAkita.BookWire.Prefix.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Prefix.count

/--
info: 'Cryptix.CertiAkita.BookWire.Prefix.shaped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Prefix.shaped

/--
info: 'Cryptix.CertiAkita.BookWire.Prefix.ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Prefix.ordered

/--
info: 'Cryptix.CertiAkita.BookWire.Prefix.encoded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Prefix.encoded

/--
info: 'Cryptix.CertiAkita.BookWire.readPrefix_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.readPrefix_valid

/--
info: 'Cryptix.CertiAkita.BookWire.readPrefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.readPrefix_iff

/--
info: 'Cryptix.CertiAkita.BookWire.Profile.ofNv?_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.Profile.ofNv?_iff

/--
info: 'Cryptix.CertiAkita.BookWire.levels_length' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.levels_length

/--
info: 'Cryptix.CertiAkita.BookWire.sites_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.sites_length

/--
info: 'Cryptix.CertiAkita.BookWire.TerminalSpec.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.TerminalSpec.extract

/--
info: 'Cryptix.CertiAkita.BookWire.terminal_of_parse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.terminal_of_parse

/--
info: 'Cryptix.CertiAkita.BookWire.terminal_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.terminal_spec

/--
info: 'Cryptix.CertiAkita.BookWire.TerminalSpec.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.TerminalSpec.dimensions

/--
info: 'Cryptix.CertiAkita.BookWire.TerminalSpec.signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.TerminalSpec.signed

/--
info: 'Cryptix.CertiAkita.BookWire.TerminalSpec.norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.TerminalSpec.norm

/--
info: 'Cryptix.CertiAkita.BookWire.TerminalSpec.noOverflow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookWire.TerminalSpec.noOverflow

/--
info: 'Cryptix.CertiAkita.Book.transition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.transition

/--
info: 'Cryptix.CertiAkita.Book.history' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.history

/--
info: 'Cryptix.CertiAkita.Book.History.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.History.order

/--
info: 'Cryptix.CertiAkita.Book.History.last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.History.last

/--
info: 'Cryptix.CertiAkita.Book.resolved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.resolved

/--
info: 'Cryptix.CertiAkita.Book.close_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.close_sound

/--
info: 'Cryptix.CertiAkita.Book.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.full

/--
info: 'Cryptix.CertiAkita.Book.verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.verified

/--
info: 'Cryptix.CertiAkita.Book.opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.opening

/--
info: 'Cryptix.CertiAkita.Book.first_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.first_trace

/--
info: 'Cryptix.CertiAkita.Book.FirstTrace.stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.FirstTrace.stage1

/--
info: 'Cryptix.CertiAkita.Book.first_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.first_stage1

/--
info: 'Cryptix.CertiAkita.Book.first_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.first_shape

/--
info: 'Cryptix.CertiAkita.Book.binary_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.binary_trace

/--
info: 'Cryptix.CertiAkita.Book.first_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.first_receipt

/--
info: 'Cryptix.CertiAkita.Book.fields_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.fields_trace

/--
info: 'Cryptix.CertiAkita.Book.value_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.value_trace

/--
info: 'Cryptix.CertiAkita.Book.fold_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.fold_trace

/--
info: 'Cryptix.CertiAkita.Book.digest_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.digest_trace

/--
info: 'Cryptix.CertiAkita.Book.levelDigest_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.levelDigest_trace

/--
info: 'Cryptix.CertiAkita.Book.products_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.products_trace

/--
info: 'Cryptix.CertiAkita.Book.products_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.products_prefix

/--
info: 'Cryptix.CertiAkita.Book.ProductTrace.receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.ProductTrace.receipt

/--
info: 'Cryptix.CertiAkita.Book.LeafTrace.receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.LeafTrace.receipt

/--
info: 'Cryptix.CertiAkita.Book.TreeTrace.receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.TreeTrace.receipt

/--
info: 'Cryptix.CertiAkita.Book.receive_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.receive_loop

/--
info: 'Cryptix.CertiAkita.Book.receive_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.receive_trace

/--
info: 'Cryptix.CertiAkita.Book.formats_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.formats_fit

/--
info: 'Cryptix.CertiAkita.Book.selected_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.selected_fit

/--
info: 'Cryptix.CertiAkita.Book.DrawTrace.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.DrawTrace.size

/--
info: 'Cryptix.CertiAkita.Book.setup_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.setup_trace

/--
info: 'Cryptix.CertiAkita.Book.SetupTrace.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.SetupTrace.shape

/--
info: 'Cryptix.CertiAkita.Book.tree_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.tree_trace

/--
info: 'Cryptix.CertiAkita.Book.FirstTrace.treeTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.FirstTrace.treeTrace

/--
info: 'Cryptix.CertiAkita.Book.frame_guard' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.frame_guard

/--
info: 'Cryptix.CertiAkita.Book.grind_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.grind_trace

/--
info: 'Cryptix.CertiAkita.Book.work_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.work_trace

/--
info: 'Cryptix.CertiAkita.Book.draw_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.draw_trace

/--
info: 'Cryptix.CertiAkita.Book.scalar_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.scalar_trace

/--
info: 'Cryptix.CertiAkita.Book.tape_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.tape_trace

/--
info: 'Cryptix.CertiAkita.Book.level_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.level_iff

/--
info: 'Cryptix.CertiAkita.Book.level_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.level_trace

/--
info: 'Cryptix.CertiAkita.Book.level_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.level_stage1

/--
info: 'Cryptix.CertiAkita.Book.level_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.level_both

/--
info: 'Cryptix.CertiAkita.Book.SecondFacts.start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.SecondFacts.start

/--
info: 'Cryptix.CertiAkita.Book.SecondFacts.addresses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.SecondFacts.addresses

/--
info: 'Cryptix.CertiAkita.Book.second_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Book.second_iff
