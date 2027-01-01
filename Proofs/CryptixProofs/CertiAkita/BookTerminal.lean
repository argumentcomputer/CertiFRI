import CryptixProofs.CertiAkita.BookTerminalField

/-!
# Direct terminal receipt for a replayed opening

The replay binds the schedule, canonical bytes, position of the two
digests and signed response. The terminal verifier applies the integer
filter to the actual tape and checks the completed fold. No inference
about digest collision resistance, analytic norm certification, or the
unresolved nonterminal matrix openings is used here.
-/

namespace Cryptix.CertiAkita.BookTerminal

open BookSparse (Challenge)

structure Draw (t : Book.Terminal) (cs : Array Challenge) : Prop where
  tape : t.tape.size = 5360
  count : cs.size = 6
  ordered : cs = ((BookSparse.survivors
    (fun i => BookSparse.accept131? (BookSparse.slot131 t.tape i)) 327 0).take 6).toArray
  valid : ∀ c ∈ cs, c.Valid BookSparse.selective ∧
    (∀ k, k < 32 → BookSparse.Norm.upper (c.row.map Challenge.signed) k ≤ BookSparse.Norm.limit) ∧
    ∃ i, i < 327 ∧ BookSparse.slot131 t.tape i / 2^42 < BookSparse.Mixed.rankSpace 11 ∧
      BookSparse.candidate131 (BookSparse.slot131 t.tape i) = c

private theorem first_survivors {bs : ByteArray} {n m : Nat} {cs : Array Challenge}
    (h : BookSparse.filtered? bs n m = some cs) :
    cs = ((BookSparse.survivors
      (fun i => BookSparse.accept131? (BookSparse.slot131 bs i)) n 0).take m).toArray := by
  rw [BookSparse.filtered_spec] at h
  dsimp only at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

theorem challenges_eq (p : BookWire.Profile) (t : Book.Terminal) :
    challenges? p t = BookSparse.filtered? t.tape 327 6 := by
  cases p <;> rfl

theorem draw_receipt {p : BookWire.Profile} {t : Book.Terminal} {cs : Array Challenge}
    (h : challenges? p t = some cs) : Draw t cs := by
  rw [challenges_eq] at h
  obtain ⟨tape,count,ok⟩ := BookSparse.filtered_valid h
  refine ⟨tape,count,first_survivors h,?_⟩
  intro c hc
  obtain ⟨strict,slot⟩ := ok c hc
  obtain ⟨valid,norm⟩ := (BookSparse.strict64_iff c).mp strict
  exact ⟨valid,norm,slot⟩

theorem verify_receipt {o : Book.Obligations} {last : Last} (ok : verify? o = some last) :
    ∃ cs, challenges? o.profile o.terminal = some cs ∧ Draw o.terminal cs ∧
      Receipt o.terminal cs last := by
  obtain ⟨cs,read,h⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨cs,read,draw_receipt read,checked_receipt h⟩

attribute [local irreducible] BookWire.terminal? Book.fields? Book.digest? Book.fold?
  Book.challengeTape? Book.loop? Book.open? Book.terminal?

theorem terminal_data {f : Fp128.Wire.Framed} {e : Book.Equation} {x : Book.Carry}
    {v : Book.Terminal} (h : Book.terminal? f e x = some v) :
    BookWire.terminal? f = some v.data ∧ v.input = x.input ∧
    e.stage.digest = some v.data.tDigest ∧ v.input.cm = v.data.t := by
  unfold Book.terminal? at h
  obtain ⟨data,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,guarded,h⟩ := Option.bind_eq_some_iff.mp h
  have bound : (e.stage.digest == some data.tDigest && x.input.cm == data.t) = true := by
    by_cases ok : (e.stage.digest == some data.tDigest && x.input.cm == data.t) = true
    · exact ok
    · simp only [guard,ok] at guarded
      contradiction
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at bound
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj done
  exact ⟨read,rfl,bound⟩

structure Wire (f : WideAir.Frame) (o : Book.Obligations) : Prop where
  profile : f.nv = o.profile.nv
  parsed : BookWire.Valid (BookWire.sites o.profile) f.proof o.frame
  terminal : BookWire.TerminalSpec o.frame o.terminal.data
  carry : o.terminal.input.cm = o.terminal.data.t
  previous : ∃ e, o.equations.getLast? = some e ∧ e.stage.digest = some o.terminal.data.tDigest
  norm : Rice.normSq o.terminal.data.z ≤ 1668080247

theorem replay_wire {f : WideAir.Frame} {o : Book.Obligations} (h : Book.replay? f = some o) :
    Wire f o := by
  obtain ⟨p,profile,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨frame,c⟩,opened,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨eqs,x⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e,last,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,terminal,done⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj done
  have parsed := (Book.opened opened).2.1
  obtain ⟨read,_,digest,carry⟩ := terminal_data terminal
  have spec := BookWire.terminal_spec (BookWire.parse_iff.mpr parsed) read
  exact ⟨(BookWire.Profile.ofNv?_iff ..).mp profile,parsed,spec,carry,⟨e,last,digest⟩,
    (Rice.decode_valid spec.rice).norm⟩

theorem replay_receipt {f : WideAir.Frame} {o : Book.Obligations} {last : Last}
    (replay : Book.replay? f = some o) (check : verify? o = some last) :
    Wire f o ∧ ∃ cs, challenges? o.profile o.terminal = some cs ∧
      Draw o.terminal cs ∧ Receipt o.terminal cs last :=
  ⟨replay_wire replay,verify_receipt check⟩

end Cryptix.CertiAkita.BookTerminal
