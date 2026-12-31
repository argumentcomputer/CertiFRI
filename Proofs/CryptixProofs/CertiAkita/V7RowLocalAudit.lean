import CryptixProofs.CertiAkita.V7RowLocal

/-! Explicit row dependencies of the recorded opening tests and their physical frames. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.RowLocal.Agree : Cryptix.CertiAkita.V7.DrawPins.Rows →
  Cryptix.CertiAkita.V7.DrawPins.Rows → List Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun c d rs => ∀ r ∈ rs, c r = d r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLocal.Agree

/--
info: def Cryptix.CertiAkita.V7.RowLocal.roots : Cryptix.CertiAkita.V7.PcsStep.Run → ℕ → List Cryptix.CertiFRI.P3.Digest64 :=
fun u n => List.ofFn (u.msg 0).inputRoots ++ List.map (fun i => (u.msg (i + 1)).commitRoot) (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLocal.roots

/--
info: def Cryptix.CertiAkita.V7.RowLocal.history : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Header →
    Cryptix.CertiAkita.V7.DrawPins.Shard → ℕ → List Cryptix.CertiFRI.P3.Digest64 :=
fun sys hdr π n =>
  [hdr.stage1Commit, π.stage2Commit, π.quotientCommit] ++ sys.preprocessedCommit.toList ++
    List.take n π.openingProof.commitPhaseCommits.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLocal.history

/--
info: def Cryptix.CertiAkita.V7.RowLocal.restrict : Cryptix.CertiAkita.V7.DrawPins.Rows →
  List Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7.DrawPins.Rows :=
fun c rs r => if r ∈ rs then c r else fun x x_1 x_2 => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLocal.restrict

/--
info: Cryptix.CertiAkita.V7.RowLocal.length : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run) (n : ℕ),
  (Cryptix.CertiAkita.V7.RowLocal.roots u n).length = u.P.batches + n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.length

/--
info: Cryptix.CertiAkita.V7.RowLocal.first : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run) (b : Fin u.P.batches) (n : ℕ),
  (u.msg 0).inputRoots b ∈ Cryptix.CertiAkita.V7.RowLocal.roots u n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.first

/--
info: @Cryptix.CertiAkita.V7.RowLocal.later : ∀ {n : ℕ} (u : Cryptix.CertiAkita.V7.PcsStep.Run) {i : ℕ},
  i < n → (u.msg (i + 1)).commitRoot ∈ Cryptix.CertiAkita.V7.RowLocal.roots u n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.later

/--
info: @Cryptix.CertiAkita.V7.RowLocal.mono : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows} {n : ℕ},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u n) →
    ∀ {m : ℕ}, m ≤ n → Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u m)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.mono

/--
info: @Cryptix.CertiAkita.V7.RowLocal.claims : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows} {n : ℕ},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u n) →
    u.P.claims (u.msg 0) c = u.P.claims (u.msg 0) d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.claims

/--
info: @Cryptix.CertiAkita.V7.RowLocal.input : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows} {n : ℕ},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u n) → u.input c = u.input d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.input

/--
info: @Cryptix.CertiAkita.V7.RowLocal.word_at : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows} {n : ℕ},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u n) →
    ∀ {i : ℕ}, i < n → u.word c i = u.word d i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.word_at

/--
info: @Cryptix.CertiAkita.V7.RowLocal.word : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u u.P.rounds) → u.word c = u.word d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.word

/--
info: @Cryptix.CertiAkita.V7.RowLocal.bad_claims : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows} {n : ℕ},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u n) →
    ∀ (θ : ℝ), u.BadClaims c θ = u.BadClaims d θ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.bad_claims

/--
info: @Cryptix.CertiAkita.V7.RowLocal.tensor_event : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows} (s : Cryptix.CertiAkita.V7.Schedule),
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u 0) →
    Cryptix.CertiAkita.V7.TensorLaw.event s u c = Cryptix.CertiAkita.V7.TensorLaw.event s u d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.tensor_event

/--
info: @Cryptix.CertiAkita.V7.RowLocal.tensor : ∀ {c d : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {f : Cryptix.CertiAkita.V7.PcsStep.Frame} (s : Cryptix.CertiAkita.V7.Schedule) (ok : f.Shape),
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots (f.actual ok) 0) →
    Cryptix.CertiAkita.V7.TensorProjection.test s f ok c = Cryptix.CertiAkita.V7.TensorProjection.test s f ok d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.tensor

/--
info: @Cryptix.CertiAkita.V7.RowLocal.fold : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows} (s : Cryptix.CertiAkita.V7.Schedule) {i : ℕ},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u (i + 1)) →
    Cryptix.CertiAkita.V7.FoldLaw.event s u c i = Cryptix.CertiAkita.V7.FoldLaw.event s u d i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.fold

/--
info: @Cryptix.CertiAkita.V7.RowLocal.accepting : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u u.P.rounds) →
    u.accepting c = u.accepting d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.accepting

/--
info: @Cryptix.CertiAkita.V7.RowLocal.pending : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u u.P.rounds) →
    ∀ (θ : ℝ) (j : ℕ), u.pending c θ j = u.pending d θ j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.pending

/--
info: @Cryptix.CertiAkita.V7.RowLocal.terminal : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u u.P.rounds) →
    ∀ (θ : ℝ) (q : u.P.queries ≤ 187),
      Cryptix.CertiAkita.V7.TailSet.miss u c θ q = Cryptix.CertiAkita.V7.TailSet.miss u d θ q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.terminal

/--
info: @Cryptix.CertiAkita.V7.RowLocal.terminal_view : ∀ {c d : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {f : Cryptix.CertiAkita.V7.PcsStep.Frame} (ok : f.Shape),
  f.params.numQueries ≤ 187 →
    Cryptix.CertiAkita.V7.RowLocal.Agree c d
        (Cryptix.CertiAkita.V7.RowLocal.roots (f.actual ok) (f.actual ok).P.rounds) →
      ∀ (θ : ℝ), (Cryptix.CertiAkita.V7.Recovery.view f).test c θ = (Cryptix.CertiAkita.V7.Recovery.view f).test d θ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.terminal_view

/--
info: Cryptix.CertiAkita.V7.RowLocal.input_size : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  f.Shape → f.roots.size = List.length f.shape
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.input_size

/--
info: Cryptix.CertiAkita.V7.RowLocal.input_roots : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame) (ok : f.Shape),
  List.ofFn ((f.actual ok).msg 0).inputRoots = f.roots.toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.input_roots

/--
info: Cryptix.CertiAkita.V7.RowLocal.commitment : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame) (ok : f.Shape) {i : ℕ},
  i < f.arities.length → ((f.actual ok).msg (i + 1)).commitRoot = f.π.openingProof.commitPhaseCommits.getD i default
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.commitment

/--
info: Cryptix.CertiAkita.V7.RowLocal.commit_roots : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame) (ok : f.Shape) {n : ℕ},
  n ≤ f.arities.length →
    List.map (fun i => ((f.actual ok).msg (i + 1)).commitRoot) (List.range n) =
      List.take n f.π.openingProof.commitPhaseCommits.toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.commit_roots

/--
info: Cryptix.CertiAkita.V7.RowLocal.prefix_eq : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame) (ok : f.Shape) {n : ℕ},
  n ≤ f.arities.length →
    Cryptix.CertiAkita.V7.RowLocal.roots (f.actual ok) n =
      f.roots.toList ++ List.take n f.π.openingProof.commitPhaseCommits.toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.prefix_eq

/--
info: Cryptix.CertiAkita.V7.RowLocal.all : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame) (ok : f.Shape),
  Cryptix.CertiAkita.V7.RowLocal.roots (f.actual ok) (f.actual ok).P.rounds =
    f.roots.toList ++ f.π.openingProof.commitPhaseCommits.toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.all

/--
info: @Cryptix.CertiAkita.V7.RowLocal.recorded : ∀ {sys : Cryptix.CertiAkita.V7.System5} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiFRI.Stark.System.FixedOk sys →
    Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
      a.batch.preamble.headers[0]? = some hdr →
        a.batch.proofs[0]? = some π →
          ∀ (shape : (Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H 0 π).Shape) {n : ℕ},
            n ≤ (Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H 0 π).arities.length →
              Cryptix.CertiAkita.V7.RowLocal.roots ((Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H 0 π).actual shape)
                  n =
                Cryptix.CertiAkita.V7.RowLocal.history sys hdr π n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.recorded

/--
info: @Cryptix.CertiAkita.V7.RowLocal.tensor_log : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {p q : Cryptix.CertiAkita.V7.PrefixPrice.Interpret}
  {G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra}
  {u v : Cryptix.CertiAkita.V7.Recovery.Wide.Witness sys extra b vk outside G},
  u.log = v.log →
    Cryptix.CertiAkita.V7.RowLocal.Agree (u.com p) (v.com q)
        (Cryptix.CertiAkita.V7.RowLocal.history (Cryptix.CertiAkita.V7.Profile.capped sys) u.hdr u.π 0) →
      u.check p = v.check q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.tensor_log

/--
info: @Cryptix.CertiAkita.V7.RowLocal.fold_log : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {p q : Cryptix.CertiAkita.V7.PrefixPrice.Interpret} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G},
  ↑k < u.f.arities.length →
    u.foldLog = v.foldLog →
      Cryptix.CertiAkita.V7.RowLocal.Agree (u.com p) (v.com q)
          (Cryptix.CertiAkita.V7.RowLocal.history (Cryptix.CertiAkita.V7.Profile.capped sys) u.hdr u.π (↑k + 1)) →
        u.foldTest p = v.foldTest q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.fold_log

/--
info: @Cryptix.CertiAkita.V7.RowLocal.terminal_log : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {p q : Cryptix.CertiAkita.V7.PrefixPrice.Interpret} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G},
  sys.fri.numQueries ≤ 187 →
    u.AtEnd →
      v.AtEnd →
        u.log = v.log →
          Cryptix.CertiAkita.V7.RowLocal.Agree (u.com p) (v.com q)
              (Cryptix.CertiAkita.V7.RowLocal.history (Cryptix.CertiAkita.V7.Profile.capped sys) u.hdr u.π ↑k) →
            u.finalTest p = v.finalTest q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.terminal_log

/--
info: @Cryptix.CertiAkita.V7.RowLocal.input_fault : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows} {n : ℕ},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u n) → u.InputFault c = u.InputFault d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.input_fault

/--
info: @Cryptix.CertiAkita.V7.RowLocal.fri_fault : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u u.P.rounds) →
    u.FriFault c = u.FriFault d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.fri_fault

/--
info: @Cryptix.CertiAkita.V7.RowLocal.tensor_miss : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows} {n : ℕ},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u n) →
    ∀ (θ : ℝ), u.TensorMiss c θ = u.TensorMiss d θ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.tensor_miss

/--
info: @Cryptix.CertiAkita.V7.RowLocal.fold_miss : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u u.P.rounds) →
    ∀ (θ : ℝ), u.FoldMiss c θ = u.FoldMiss d θ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.fold_miss

/--
info: @Cryptix.CertiAkita.V7.RowLocal.query_miss : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u u.P.rounds) →
    ∀ (θ : ℝ), u.QueryMiss c θ = u.QueryMiss d θ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.query_miss

/--
info: @Cryptix.CertiAkita.V7.RowLocal.cause : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u u.P.rounds) →
    ∀ (θ : ℝ), Cryptix.CertiAkita.V7.PcsPart.cause u c θ = Cryptix.CertiAkita.V7.PcsPart.cause u d θ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.cause

/--
info: @Cryptix.CertiAkita.V7.RowLocal.evidence : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {c d : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots u u.P.rounds) →
    ∀ (θ : ℝ) (s : Cryptix.CertiAkita.V7.PcsPart.Site),
      Cryptix.CertiAkita.V7.PcsPart.evidence u c θ s = Cryptix.CertiAkita.V7.PcsPart.evidence u d θ s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.evidence

/--
info: @Cryptix.CertiAkita.V7.RowLocal.located : ∀ {c d : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {f : Cryptix.CertiAkita.V7.PcsStep.Frame} (ok : f.Shape),
  Cryptix.CertiAkita.V7.RowLocal.Agree c d (Cryptix.CertiAkita.V7.RowLocal.roots (f.actual ok) (f.actual ok).P.rounds) →
    ∀ (θ : ℝ) (s : Cryptix.CertiAkita.V7.PcsPart.Site),
      Cryptix.CertiAkita.V7.PcsPart.located f c θ s = Cryptix.CertiAkita.V7.PcsPart.located f d θ s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.located

/--
info: Cryptix.CertiAkita.V7.RowLocal.agree_restrict : ∀ (c : Cryptix.CertiAkita.V7.DrawPins.Rows)
  (rs : List Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.RowLocal.Agree c (Cryptix.CertiAkita.V7.RowLocal.restrict c rs) rs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.agree_restrict

/--
info: @Cryptix.CertiAkita.V7.RowLocal.outside : ∀ {c : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {rs : List Cryptix.CertiFRI.P3.Digest64} {r : Cryptix.CertiFRI.P3.Digest64},
  r ∉ rs → Cryptix.CertiAkita.V7.RowLocal.restrict c rs r = fun x x_1 x_2 => none
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.outside

/--
info: Cryptix.CertiAkita.V7.RowLocal.history_length : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (hdr : Cryptix.CertiAkita.V7.DrawPins.Header) (π : Cryptix.CertiAkita.V7.DrawPins.Shard) (n : ℕ),
  (Cryptix.CertiAkita.V7.RowLocal.history sys hdr π n).length ≤ 4 + n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.history_length

/--
info: @Cryptix.CertiAkita.V7.RowLocal.sampled : ∀ {sys : Cryptix.CertiAkita.V7.System5} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiFRI.Stark.System.FixedOk sys →
    Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
      a.batch.preamble.headers[0]? = some hdr →
        a.batch.proofs[0]? = some π →
          ∀ (c : Cryptix.CertiAkita.V7.DrawPins.Rows) (θ : ℝ) (s : Cryptix.CertiAkita.V7.PcsPart.Site),
            have f := Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H 0 π;
            have rs := Cryptix.CertiAkita.V7.RowLocal.history sys hdr π f.arities.length;
            rs.length ≤ 36 ∧
              Cryptix.CertiAkita.V7.PcsPart.located f c θ s =
                Cryptix.CertiAkita.V7.PcsPart.located f (Cryptix.CertiAkita.V7.RowLocal.restrict c rs) θ s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLocal.sampled

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.length

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.first

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.later' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.later

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.mono

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.claims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.claims

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.input

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.word_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.word_at

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.word

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.bad_claims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.bad_claims

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.tensor_event' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.tensor_event

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.tensor

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.fold

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.accepting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.accepting

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.pending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.pending

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.terminal

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.terminal_view' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.terminal_view

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.input_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.input_size

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.input_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.input_roots

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.commitment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.commitment

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.commit_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.commit_roots

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.prefix_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.prefix_eq

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.all

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.recorded

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.tensor_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.tensor_log

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.fold_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.fold_log

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.terminal_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.terminal_log

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.input_fault' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.input_fault

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.fri_fault' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.fri_fault

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.tensor_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.tensor_miss

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.fold_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.fold_miss

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.query_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.query_miss

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.cause' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.cause

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.evidence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.evidence

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.located' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.located

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.agree_restrict' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.agree_restrict

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.outside' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.outside

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.history_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.history_length

/--
info: 'Cryptix.CertiAkita.V7.RowLocal.sampled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLocal.sampled
