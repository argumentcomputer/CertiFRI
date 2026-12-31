import Cryptix.CertiAkita.OuterV2Prover
import Cryptix.CertiAkita.OuterV2Pinned
import Lean

/-!
# Indexed GKR V2 fixture with a binary root and two four-way layers

All 32 leaves contain a nonzero interaction. Each signed pair occurs
in opposite halves, so only the two public terms survive at the root.
The 12 successful nonces are stored with the scalar vectors to keep
the search out of routine builds.
-/

namespace CryptixTest.CertiAkita.OuterV2

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterLogUp
open Cryptix.CertiAkita.OuterGkr

abbrev a := V2.Pinned.a
abbrev b := V2.Pinned.b
def ctx := V2.Pinned.ctx (Ext.embed 6)
abbrev groups := V2.Pinned.groups

def checkLeaf (xs : Array (List Entry)) (s : State) : Bool :=
  decide (xs.size = 2^s.point.length) && V2.checkLeaf ctx xs s

/-- Generated with `V2.prove? ctx 5 65536 groups`. Blocks are laid out
as the root denominator and the layers at parent depths 0, 1 and 3. -/
def fixture : ByteArray :=
  Ext.encodeList [
    ⟨184220362144334502357766373044846993523, 122225165968228326519096143629701202803⟩] ++
  le 4 6934 ++
  Ext.encodeList [
    ⟨1111815582043106705408, 438889076986295615488⟩,
    ⟨340282366920938462590361451908234772449, 340282366920938463366234678167094722529⟩,
    ⟨630121913067412914176, 275970716687847129088⟩,
    ⟨603839271317763260416, 36528720226617393152⟩] ++
  le 4 3486 ++
  le 4 4446 ++
  Ext.encodeList [
    ⟨154517304884581120449112657920202745632, 299283838538107374250144910307242813148⟩,
    ⟨166930926662408433768267130176796141383, 100252862418062756919683494746608682288⟩,
    ⟨189295503458815864357960651941060775351, 299920446708108302601318710608454485192⟩,
    ⟨115001524694830196612311379378821756983, 193537396072092923949358663243831915607⟩,
    0] ++
  le 4 7813 ++
  Ext.encodeList [
    ⟨180212734420991190985368799055151108310, 249710012894822360991908152988698607861⟩,
    ⟨324643773878613757920393839909873386157, 289428604272786416551341374546002720450⟩,
    ⟨71744569506810287309929678860935000487, 178849953113651972714116693058505716030⟩,
    ⟨115591395273160809679694605790006315030, 214098961907477559408634829142126697175⟩,
    ⟨148204187560093941317539580723606757220, 284043917342770399728783623449486703885⟩,
    ⟨91472, 17488⟩,
    ⟨772016, 215440⟩,
    ⟨220187400714061483096930693851600290370, 60923913391506779637403195500552504009⟩] ++
  le 4 5782 ++
  le 4 14322 ++
  le 4 678 ++
  Ext.encodeList [
    ⟨313778125645831289668345064548349754059, 15065139150631896163203244542036398738⟩,
    ⟨47048847774239481161555686434105763804, 32783652162445951614861350560549014085⟩,
    ⟨160215900428695707836905679447347070936, 231063182814984670704630513462646748217⟩,
    ⟨111122688866717460400823432392911155195, 34855055449305326569574668851898764087⟩,
    ⟨26303803057650770635137555539159832283, 250285528911257171629309813191157241441⟩] ++
  le 4 2769 ++
  Ext.encodeList [
    ⟨149692567538144963834284099739738720428, 75113086796548386208724910891819429297⟩,
    ⟨214586485041283034266490460286991542089, 90370267527376703446288602300225501603⟩,
    ⟨44373947637896477167822445175992561426, 199067425613484701526879934020445682364⟩,
    ⟨200200704549581197832237299028386457006, 310038643547028083321530806306539254961⟩,
    ⟨35564849741634820516668389877695761650, 260848052646531695972604222061113643316⟩] ++
  le 4 10359 ++
  Ext.encodeList [
    ⟨313074763112026531598365191861294429548, 260892378893863601646676679803025828726⟩,
    ⟨19869701253729872722702889801432555338, 34928792858269591057284790646873782922⟩,
    ⟨36274830580479134137807186812230378876, 167815211841810752644198053364182978757⟩,
    ⟨20711536906222649756287826551278897055, 137150435350432611529243886207410644893⟩,
    0] ++
  le 4 7761 ++
  Ext.encodeList [
    ⟨48049503371241922764504638477510628501, 237565886119185838607033219709412106503⟩,
    ⟨70220384948018554415817767501619765521, 331128762014603753614297888551669667565⟩,
    ⟨70220384948018554415817767501619765521, 331128762014603753614297888551669667565⟩,
    ⟨93207051734662247033236795817580392251, 191843116128561922551383482519971371128⟩,
    ⟨148725814043008745329514401879291738549, 241307640149984387913805406460279172538⟩,
    ⟨284471030281407162715507865185289172438, 54799982776640030962804064776484575349⟩,
    ⟨284471030281407162715507865185289172437, 54799982776640030962804064776484575348⟩,
    ⟨236581153736605515566056321015874842230, 94103330851307645856841275503409350283⟩] ++
  le 4 254 ++
  le 4 2605

def expected : State :=
  ⟨⟨3799302787303756732, 5447219727422692863, 968584105525032672, 10757441928854051749,
    1930527380894473403, 685283011101962, 4986170167010214754, 5701266758132027130⟩,
   [⟨156244631673568975923273765866308284270, 207135236700778893765715081242203865201⟩,
    ⟨100483468225028318700343805022317073340, 198439778149363127088514167229175609056⟩,
    ⟨231068801710370504901225864835139847724, 191929612798428010434248328602031939401⟩,
    ⟨201415133775797201754131583126166214576, 48123915639013923969920897274420132444⟩,
    ⟨305172174446929186255465723679177617241, 4576802453167354924538359439158916218⟩],
   ⟨⟨131942258095163760214950132075883246956, 62422013210672244116831555680170180538⟩,
    ⟨124297226930278287002191847281783661833, 75618378363739000849540482426161862189⟩⟩⟩

theorem fixture_size : fixture.size = V2.byteSize 5 := by
  simp only [fixture, ByteArray.size_append, Ext.encodeList_size, List.length_cons,
    List.length_nil, le_size]
  rfl

#guard fixture.size == 1360 && V2.queries 5 == 12
#guard V2.replay? ctx 5 fixture == some expected
#guard V2.verify ctx 5 fixture (checkLeaf groups)
#guard V2.verifyTable ctx 5 groups fixture
#guard !V2.verifyTable ctx 5 groups.pop fixture
#guard !V2.verifyTable ctx 5 (groups.push []) fixture
#guard !V2.verifyTable ctx 5 (groups.set! 31 []) fixture
#guard !V2.verify ctx 5 fixture (checkLeaf (groups.set! 0 []))
#guard !V2.verify ctx 5 fixture (fun _ => false)

-- Rebuild the first polynomial of the last layer from the table
-- using the saved nonce. Changing the number of remaining layers
-- must invalidate the three-bit prefix.
private def checkMessage : Bool := Id.run do
  let some start := V2.initial? ctx 5 fixture | return false
  let some s := V2.walkWith V2.Key.blake ctx.anchor start fixture 3 1 | return false
  if (V2.walkWith V2.Key.blake ctx.anchor start fixture 3 0).isSome then return false
  let some p := V2.parse? .four 3 (fixture.extract (V2.byteSize 3) fixture.size) | return false
  if h : s.point.length = 3 then
    let l : V2.Layer := ⟨.four, 3, 0, ctx.anchor, s.point, by decide, by decide, h⟩
    let some lam := OuterRound.draw? (V2.Key.mc l s.link s.node p.mc).blake | return false
    let f := lookup (groups.map (group ctx.alpha ctx.beta))
    let m := fastMessage .four 3 s.point lam f [] (mix lam s.node)
    return m.encode (p.chain.extract 160 164) == p.chain.extract 0 164
  else return false

#guard checkMessage

-- No work is needed if the tree consists of the root alone.
#guard (V2.prove? ctx 0 0 #[[a,b]]).isSome
#guard (V2.prove? ctx 1 0 #[[a],[b]]).isNone
#guard (V2.prove? ctx 5 0 groups).isNone
#guard (V2.prove? ctx 5 (2^32+1) groups).isNone
#guard (V2.prove? ctx 258 0 groups).isNone
#guard (V2.prove? ctx 4 0 groups).isNone
#guard (V2.prove? ctx 0 0 #[[a]]).isNone

private def rejects (bs : ByteArray) := (V2.replay? ctx 5 bs).isNone
private def flip (i : Nat) := fixture.set! i (fixture[i]! ^^^ 1)

-- Every mix, sum-check, low-fold and high-fold nonce is bound.
#guard [32,164,168,332,592,596,600,764,928,1092,1352,1356].all (rejects ∘ flip)
-- Denominator, binary and four-way child claims, and all four polynomials.
#guard [0,36,172,336,604,768,932,1096,1351].all (rejects ∘ flip)
-- Reject a noncanonical scalar in a sum-check and one in the last child list.
#guard [172,1096].all fun i =>
  rejects (fixture.extract 0 i ++ le 16 q ++ fixture.extract (i+16) fixture.size)
#guard rejects (fixture.push 0) && rejects (fixture.extract 0 1359)
#guard (V2.replay? ctx 4 fixture).isNone
#guard (V2.replay? {ctx with anchor := .zero} 5 fixture).isNone
#guard (V2.replay? {ctx with publicEntries := [b,a]} 5 fixture).isNone
#guard (OuterGkr.replay? ctx 5 fixture).isNone

def stdin := (Ext.embed 6).encode ++ fixture

#guard stdin.size == 1392 && V2.Pinned.verify stdin
#guard !V2.Pinned.verify ((Ext.embed 7).encode ++ fixture)
#guard !V2.Pinned.verify ((Ext.mk 6 1).encode ++ fixture)
#guard !V2.Pinned.verify (le 16 q ++ stdin.extract 16 stdin.size)
#guard !V2.Pinned.verify (le 16 6 ++ le 16 q ++ fixture)
#guard !V2.Pinned.verify (stdin.extract 0 (stdin.size-1))
#guard !V2.Pinned.verify (stdin.push 0)

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  let b ← IO.FS.readBinFile (dir / "vectors" / "gkr_v2.bin")
  unless b == fixture do throwError "indexed GKR binary fixture differs"

end CryptixTest.CertiAkita.OuterV2
