import Cryptix.CertiAkita.RootSound
import CryptixProofs.CertiAkita.RootSupport
import CryptixProofs.CertiAkita.TerminalRepetition

/-!
# Missing root openings and failed recovery are different events

The extra oracle key identifies the full statement and both paths.
It is computed from the original prefix before any extra answers
are read. A missing opening forces all challenges into a small set.
The executable extractor instead needs actual sibling pairs among
the observed slots.
-/

noncomputable section

namespace Cryptix.CertiAkita.RootBatch

open Cryptix.CertiFRI.Oracle
open scoped Classical

variable {q : ℕ} [NeZero q] (p : Params q) (tries cap : ℕ)

def readStatement (x : Key p tries) : FoldExtract.Statement q :=
  let h := x.1.1
  let point := h.2.1
  let payload := h.2.2.2.1
  ⟨⟨h.1.1,h.1.2⟩,⟨payload.1,payload.2⟩,⟨point.1,point.2.1,List.ofFn point.2.2⟩,h.2.2.1,cap⟩

def readPaths (x : Key p tries) : FoldExtract.Paths p :=
  ⟨fun i => ⟨(x.2 i).1.1,(x.2 i).1.2⟩,fun i => ⟨(x.2 i).2.1,(x.2 i).2.2⟩⟩

def unsupported (x : Key p tries) {k : ℕ} (ys : Fin k → TerminalBatch.Word) :=
  let st := readStatement p tries cap x
  let paths := readPaths p tries x
  (¬ ∃ out, FoldExtract.WeakOpening p st paths out) ∧
    ∀ i, possible p st paths (challenge p (ys i))

theorem unsupported_rate (width : p.count ≤ 256) (hhalf : half q + half q = 1)
    (x : Key p tries) (k : ℕ) :
    FractionLE (fun ys : Fin k → TerminalBatch.Word => unsupported p tries cap x ys) (1 / 2^k) := by
  let st := readStatement p tries cap x
  let paths := readPaths p tries x
  by_cases ok : ∃ out, FoldExtract.WeakOpening p st paths out
  · exact (FractionLE.false.mono_left fun _ h => h.1 ok).mono_right (by positivity)
  exact (all_rate _ (possible_rate p st paths _ hhalf width ok) k).mono_left fun _ h => h.2

variable {σ : Type} (o : Oracle q σ) (k : ℕ) (f : Qrom.Frame q)

def admitted (G : Draw p o.tries k) :=
  verifyPacket p o f.commitment f.point f.value cap k G f.bytes = true

def hasSource : Prop :=
  ∃ d, read? p o f.commitment f.point f.value cap k f.bytes = some d ∧
    ∃ out, FoldExtract.WeakOpening p
      (statement f.commitment f.point f.value cap d.1.opening) (FoldRows.paths p d.1.table) out

def recovered (G : Draw p o.tries k) :=
  ∃ out, extract? p o f.commitment f.point f.value cap k G f.bytes = some out ∧
    Valid p o f.commitment f.point f.value cap k G f.bytes out

def emptyKey : Key p tries := (TerminalBatch.defaultKey p tries,fun _ => ((0,0),(0,0)))

def selectedKey : Key p o.tries :=
  match read? p o f.commitment f.point f.value cap k f.bytes with
  | none => emptyKey p o.tries
  | some d => request p f.commitment f.point f.value o d.1

theorem key_recovers (d : Data p k)
    (h : read? p o f.commitment f.point f.value cap k f.bytes = some d) :
    readStatement p o.tries cap (selectedKey p cap o k f) =
        statement f.commitment f.point f.value cap d.1.opening ∧
    readPaths p o.tries (selectedKey p cap o k f) = FoldRows.paths p d.1.table := by
  have adm := (read_valid p o _ _ _ _ _ _ _ h).2.2.2.2
  have shape : f.point.blocks.length = p.vars := adm.2.2.2.1.2.2.1
  rw [selectedKey,h]
  refine ⟨?_,rfl⟩
  simp only [readStatement,request,TerminalBatch.key,TerminalBatch.blocks f.point shape]
  rfl

theorem missing_mark (G : Draw p o.tries k) (h : admitted p cap o k f G)
    (no : ¬hasSource p cap o k f) :
    unsupported p o.tries cap (selectedKey p cap o k f)
      (fun i => G (selectedKey p cap o k f,i)) := by
  obtain ⟨d,hd,all⟩ := (accepted_iff ..).mp h
  have ⟨st,paths⟩ := key_recovers p cap o k f d hd
  unfold unsupported
  rw [st,paths]
  refine ⟨fun e => no ⟨d,hd,e⟩,?_⟩
  rw [selectedKey,hd]
  exact fun i => ⟨_,all i⟩

theorem failure_mark (G : Draw p o.tries k) (h : admitted p cap o k f G)
    (fail : ¬recovered p cap o k f G) :
    ¬Covered p (fun i => challenge p (G (selectedKey p cap o k f,i))) := by
  obtain ⟨d,hd,_⟩ := (accepted_iff ..).mp h
  rw [selectedKey,hd]
  intro covered
  exact fail ((covered_iff ..).mp ((covered_at _ _ _ _ _ _ _ _ _ hd h).mpr covered))

end Cryptix.CertiAkita.RootBatch
