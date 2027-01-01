import CryptixProofs.CertiAkita.DirectControlDigestProgram

/-!
# Provenance of both comparison entries

Every retained work label contributes its own ordered prefix trace.
A successful seed read contributes the actual PFold03 address and
its reply. No query is added to the trace to establish the witness.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Digest

open Cryptix.CertiFRI.Oracle (OracleComp)
open LinkDigest (Space)
open TraceLine (Hash)
open Direct.Tail (Header)
open Direct.Tail.Replay (Route)
open Direct.Tail.Sign (selectHeader seedTag)
open Product.Physical
open Fork.Tail (Output)
open OracleReplay (trace trace_bind)
open DigitCheck (andThen? run_next)

theorem seed_log (h : Header) (H : Hash) {entry : Entry}
    (ok : (readSeed h).run H = some entry) :
    entry.answer = H entry.site ∧ (entry.site,H entry.site) ∈ trace H (readSeed h) := by
  unfold readSeed at *
  split at ok
  · next room =>
    rw [dite_eq_left room,trace]
    rw [OracleComp.run_queryBind,OracleComp.run_pure] at ok
    obtain rfl := Option.some.inj ok
    exact ⟨rfl,List.mem_cons_self⟩
  · cases ok

variable {W : Type} (r : Route W)

theorem fetch_log (w : W) (H : Hash) {entry : Entry}
    (ok : (fetch r w).run H = some entry) :
    entry.answer = H entry.site ∧ (entry.site,H entry.site) ∈ trace H (fetch r w) := by
  rw [fetch,run_next] at ok
  obtain ⟨h,parsed,yes⟩ := Option.bind_eq_some_iff.mp ok
  have logged := seed_log h H yes
  rw [fetch,andThen?,trace_bind,parsed]
  exact ⟨logged.1,List.mem_append.mpr (.inr logged.2)⟩

theorem batch_trace (ws : List W) (H : Hash) :
    trace H (batch r ws) = ws.flatMap fun w => trace H (fetch r w) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [batch,trace_bind,trace,List.append_nil,List.flatMap_cons,ih]

theorem program_trace (a : Profile) (data : Output W a) (H : Hash) :
    trace H (program r a data) = trace H (fetch r data.1) ++
      (retained a data.2.1).flatMap fun w => trace H (fetch r w) := by
  simp only [program,gather,trace_bind,trace,List.append_nil,batch_trace]

theorem report_origin {head : Option Entry} {items : List (Option Entry)} {out : Pair.Output}
    (yes : report head items = some out) :
    ∃ x y : Entry, head = some x ∧ some y ∈ items ∧ x.site.message ≠ y.site.message ∧
      x.answer = y.answer ∧ out = .digest seedTag x.site.message y.site.message := by
  cases head with
  | none => cases yes
  | some x =>
    rw [report] at yes
    cases found : items.find? (passes x) with
    | none => rw [found] at yes; cases yes
    | some item =>
      have hit := List.find?_some found
      cases item with
      | none => cases hit
      | some y =>
        rw [found] at yes
        rw [passes,decide_eq_true_eq] at hit
        exact ⟨x,y,rfl,List.mem_of_find?_eq_some found,hit.1,hit.2,(Option.some.inj yes).symm⟩

theorem report_complete {x y : Entry} {items : List (Option Entry)}
    (mem : some y ∈ items) (ne : x.site.message ≠ y.site.message)
    (same : x.answer = y.answer) : ∃ out, report (some x) items = some out := by
  have hit : passes x (some y) = true := decide_eq_true ⟨ne,same⟩
  rw [report]
  cases found : items.find? (passes x) with
  | none => exact False.elim (List.find?_eq_none.mp found _ mem hit)
  | some item =>
    have ok := List.find?_some found
    cases item with
    | none => cases ok
    | some z => exact ⟨_,rfl⟩

theorem logged (a : Profile) (data : Output W a) (H : Hash) {out : Pair.Output}
    (yes : (program r a data).run H = some out) :
    ∃ l t : Space, l.personal = seedTag ∧ t.personal = seedTag ∧
      l.message ≠ t.message ∧ H l = H t ∧ out = .digest seedTag l.message t.message ∧
      (l,H l) ∈ trace H (program r a data) ∧ (t,H t) ∈ trace H (program r a data) := by
  rw [program_run] at yes
  obtain ⟨x,y,head,member,ne,same,result⟩ := report_origin yes
  obtain ⟨w,inside,right⟩ := List.mem_map.mp member
  obtain ⟨l,pl⟩ := fetch_log r data.1 H head
  obtain ⟨t,pt⟩ := fetch_log r w H right
  rw [program_trace]
  exact ⟨x.site,y.site,x.label,y.label,ne,l.symm.trans (same.trans t),result,
    List.mem_append.mpr (.inl pl),List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨w,inside,pt⟩))⟩

end Cryptix.CertiAkita.Direct.Control.Digest
