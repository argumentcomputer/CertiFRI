import CryptixProofs.CertiAkita.WeightedLater

/-!
# Excluding marks on the observed M22 keys

The current message is read from its recorded hash. Each alpha test
uses only the preceding state, including the original free entry for
the first sum-check step. For work queries the preceding database
lookup fixes whether the test is intermediate or terminal.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Later

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

variable {seed : Entry.Seed} {D : Table} {k : ℕ} {st : Digest64} {a b : EF}
  {d : Digest64} {y m : WhirQromY} {r n : UInt64}

private theorem absorb_key (r : UInt64) (st d : Digest64) :
    branch (absorb1Key r st d) = .absorb r st (digest64Bytes d) := by
  simp only [branch,absorbKeyInfoOfOpt,absorb1Key,beq_self_eq_true,ite_true,
    BoundedBytes.toByteArray_ofByteArray,decodeAbsorbMsg_absorbMsg]

private theorem work_key (n : UInt64) (st : Digest64) :
    branch (powKey n st) = .work st := by
  simp only [branch,absorbKeyInfoOfOpt,powKeyInfoOfOpt,powKey,
    show (Blake2bDomain.whirPow == .whirAbsorb) = false by decide,
    Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,
    BoundedBytes.toByteArray_ofByteArray,decodePowMsg_powMsg,Option.elim_some]

attribute [local irreducible] dbInterSc1 dbInterSc2 dbInterSc3 Entry.atRound Steps.message
  Inter.answer dbAbsorbInfo absorb1Key scHashKey powKey

private theorem no_abs (clean : ¬Hit seed D) (key : D (absorb1Key r st d) = some y)
    {j : ℕ} (idx : (r.toNat-3)/6 = k) (slot : r.toNat%6 = j)
    (lo : 9 ≤ r.toNat) (hi : r.toNat ≤ 30) :
    ¬tag seed k D st (digest64Bytes d) j y := by
  intro bad
  apply clean
  refine ⟨_,_,key,?_⟩
  rw [mark,absorb_key]
  exact ⟨lo,hi,by rwa [idx,slot]⟩

theorem no_sc₁ {e : RoundEntryState (Inter.ctx.mAt (k+1)+3)}
    (nc : ¬DbHasCollision whirObs D) (clean : ¬Hit seed D) (lo : 1 ≤ k) (hi : k < 5)
    (entry : Entry.atRound seed k D st = some e)
    (hash : D (scHashKey a b) = some m) (key : D (absorb1Key (base k+1) st (m 0)) = some y) :
    ¬Inter.answer (Inter.test₁ k D e a b) y := by
  have rn : (base k+1).toNat = 6*k+3 := by simp [base,Nat.toUInt64,UInt64.toNat_add];omega
  have h := no_abs (k := k) (j := 3) clean key (by omega) (by omega) (by omega) (by omega)
  rw [tag] at h
  exact fun x => h ⟨e,a,b,entry,Steps.message_eq nc hash,x⟩

theorem no_sc₂ {e : InterSc1State (Inter.ctx.mAt (k+1))}
    (nc : ¬DbHasCollision whirObs D) (clean : ¬Hit seed D) (lo : 1 ≤ k) (hi : k < 5)
    (prev : dbInterSc1 (Entry.atRound seed k) (base k) D st = some e)
    (hash : D (scHashKey a b) = some m) (key : D (absorb1Key (base k+2) st (m 0)) = some y) :
    ¬Inter.answer (Inter.test₂ k D e a b) y := by
  have rn : (base k+2).toNat = 6*k+4 := by simp [base,Nat.toUInt64,UInt64.toNat_add];omega
  have h := no_abs (k := k) (j := 4) clean key (by omega) (by omega) (by omega) (by omega)
  rw [tag] at h
  exact fun x => h ⟨e,a,b,prev,Steps.message_eq nc hash,x⟩

theorem no_sc₃ {e : InterSc2State (Inter.ctx.mAt (k+1))}
    (nc : ¬DbHasCollision whirObs D) (clean : ¬Hit seed D) (lo : 1 ≤ k) (hi : k < 5)
    (prev : dbInterSc2 (Entry.atRound seed k) (base k) D st = some e)
    (hash : D (scHashKey a b) = some m) (key : D (absorb1Key (base k+3) st (m 0)) = some y) :
    ¬Inter.answer (Inter.test₃ k D e a b) y := by
  have rn : (base k+3).toNat = 6*k+5 := by simp [base,Nat.toUInt64,UInt64.toNat_add];omega
  have h := no_abs (k := k) (j := 5) clean key (by omega) (by omega) (by omega) (by omega)
  rw [tag] at h
  exact fun x => h ⟨e,a,b,prev,Steps.message_eq nc hash,x⟩

theorem no_ood {root : Digest64}
    (clean : ¬Hit seed D) (lo : 1 ≤ k) (hi : k+1 < 5)
    (key : D (absorb1Key (base k+4) st root) = some y) :
    ¬Peel.oodAnswer (Inter.candidates (k+1) D root) y := by
  have rn : (base k+4).toNat = 6*k+6 := by simp [base,Nat.toUInt64,UInt64.toNat_add];omega
  have h := no_abs (k := k) (j := 0) clean key (by omega) (by omega) (by omega) (by omega)
  rw [tag] at h
  exact fun x => h ⟨hi,root,decodeDigest64_digest64Bytes _,x⟩

private theorem no_work (clean : ¬Hit seed D) (key : D (powKey n st) = some y)
    {prev : Digest64} {bs : ByteArray} {z : WhirQromY}
    (read : dbAbsorbInfo D st = some (r,prev,bs,z)) (lo : 8 < r.toNat) :
    ¬powAt seed D st r y := by
  intro bad
  apply clean
  refine ⟨_,_,key,?_⟩
  rw [mark,work_key]
  exact ⟨r,prev,bs,z,read,lo,bad⟩

theorem no_pow {s : InterOodValState (Inter.ctx.mAt (k+1))}
    (clean : ¬Hit seed D) (lo : 1 ≤ k) (hi : k+1 < 5)
    (h : Inter.leaves k < 64) (space : Inter.count k +60 ≤ 192)
    (prev : dbInterOodVal (Entry.atRound seed k) (base k) D st = some s)
    (key : D (powKey n st) = some y) :
    ¬Inter.queryAnswer h space (Inter.badLeaves k D s) (Inter.shift k D s) y := by
  have rd := prev
  rw [dbInterOodVal] at rd
  obtain ⟨⟨i,s₀,bs,z⟩,read,rd⟩ := Option.bind_eq_some_iff.mp rd
  dsimp only at rd
  split at rd
  next ok =>
    have rn : i.toNat = 6*k+7 := by
      rw [beq_iff_eq.mp ok]
      simp [base,Nat.toUInt64,UInt64.toNat_add];omega
    have no := no_work clean key read (by omega)
    rw [powAt,ite_eq_right (by omega),ite_eq_left (by omega),
      show (i.toNat-7)/6 = k by omega] at no
    exact fun x => no ⟨h,space,s,prev,x⟩
  next => cases rd

theorem no_final {v : FinalResStateGen Inter.ctx} (clean : ¬Hit seed D)
    (prev : Entry.finalRes seed D st = some v)
    (key : D (powKey n st) = some y) :
    ¬Inter.terminalBad D v.s3 v.residual y := by
  have rd := prev
  rw [Entry.finalRes,Entry.residual] at rd
  obtain ⟨⟨i,s₀,bs,z⟩,read,rd⟩ := Option.bind_eq_some_iff.mp rd
  dsimp only at rd
  split at rd
  next ok =>
    have rn : i.toNat = 30 := by rw [beq_iff_eq.mp ok];rfl
    have no := no_work clean key read (by omega)
    rw [powAt,ite_eq_left rn] at no
    exact fun x => no ⟨v,prev,x⟩
  next => cases rd

end Cryptix.CertiAkita.BlindedHop.Weighted.Later
