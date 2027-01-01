import CryptixProofs.CertiAkita.LinkDigestKey

/-!
# Seed and report inputs on the same digest chain

The seed input copies the commitment root into its second part. The
report input copies the resulting seed into its first part. The
canonical 17,904-byte report region excludes the nonce and the
quadratic sumcheck bodies.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkDigest

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open Fp128 (F le)

structure Seed where
  ctx : ByteArray
  root : Digest64
  air : ByteArray
  nonce : Fin 16
  ctxSize : ctx.size = 280
  airBound : air.size ≤ 2^20
  deriving DecidableEq

structure Bind where
  seed : Digest64
  reports : ByteArray
  size : reports.size = 17904
  deriving DecidableEq

private def octets (n : ℕ) (b : ByteArray) : Fin n → Fin 256 :=
  fun i => (b[i.val]?.getD 0).toFin

private theorem octets_inj {n : ℕ} {x y : ByteArray} (len : x.size = y.size)
    (bound : x.size ≤ n) (same : octets n x = octets n y) : x = y := by
  apply ByteArray.ext_getElem len
  intro i hx hy
  have elem := congrFun same ⟨i,hx.trans_le bound⟩
  simp only [octets,getElem?_pos x i hx,getElem?_pos y i hy,Option.getD_some] at elem
  exact UInt8.toNat_inj.mp (congrArg Fin.val elem)

private def seedCode (x : Seed) :=
  (octets 280 x.ctx,x.root,(⟨x.air.size,Nat.lt_succ_of_le x.airBound⟩ : Fin (2^20+1)),
    octets (2^20) x.air,x.nonce)

private theorem seedCode_injective : Function.Injective seedCode := by
  rintro ⟨ctx,r,a,i,hc,ha⟩ ⟨ctx',r',a',i',hc',_⟩ h
  simp only [seedCode,Prod.mk.injEq] at h
  obtain ⟨context,rfl,len,air,rfl⟩ := h
  have same : a.size = a'.size := congrArg Fin.val len
  have c := octets_inj (hc.trans hc'.symm) hc.le context
  have e := octets_inj same ha air
  subst ctx' a'
  rfl

instance seedFinite : Fintype Seed := Fintype.ofInjective seedCode seedCode_injective

instance bindFinite : Fintype Bind :=
  Fintype.ofInjective (fun x : Bind => (x.seed,octets 17904 x.reports)) (by
    rintro ⟨d,r,hr⟩ ⟨d',r',hr'⟩ he
    obtain ⟨rfl,eq⟩ := Prod.mk.inj he
    have same := octets_inj (hr.trans hr'.symm) hr.le eq
    subst r'
    rfl)

inductive Key where
  | start (x : Seed)
  | bind (x : Bind)
  | step (x : Message)
  deriving DecidableEq, Fintype

def Key.prev : Key → Digest64
  | .start x => x.root
  | .bind x => x.seed
  | .step x => x.prev

abbrev FullAddr := Qrom.Chain.Address Key 15
abbrev Full := Qrom.Chain.Oracle Key 15

def fullTag : FullAddr → String
  | .inl (.start _) => "IX.Akita.LSeed01"
  | .inl (.bind _) => "IX.Akita.LBody01"
  | .inl (.step x) => tag (.inl x)
  | .inr t => tag (.inr t)

def fullParts : FullAddr → List ByteArray
  | .inl (.start x) => [x.ctx,x.root.toBytes,x.air,le 4 x.nonce.val]
  | .inl (.bind x) => [x.seed.toBytes,x.reports]
  | .inl (.step x) => parts (.inl x)
  | .inr t => parts (.inr t)

def fullHash : Full := fun a => toDigest (WideAir.hashParts (fullTag a) (fullParts a))

theorem start_hash (ctx : ByteArray) (d : P3.Digest64) (air : ByteArray) (nonce : Fin 16)
    (size : ctx.size = 280) (bound : air.size ≤ 2^20) :
    fullHash (.inl (.start ⟨ctx,toDigest d,air,nonce,size,bound⟩)) =
      toDigest (LinkWire.seedHash ctx d air nonce.val) := rfl

theorem bind_hash (d : P3.Digest64) (wire : ByteArray)
    (size : (wire.extract 4 LinkWire.roundsStart).size = 17904) :
    fullHash (.inl (.bind ⟨toDigest d,wire.extract 4 LinkWire.roundsStart,size⟩)) =
      toDigest (LinkWire.bodyHash d wire) := rfl

theorem full_step (m : Message) : fullHash (.inl (.step m)) = hash (.inl m) := rfl

theorem full_draw (d : Digest64) (i : Fin 16) :
    fullHash (.inr (((),d),i)) = row hash d i := rfl

end Cryptix.CertiAkita.LinkDigest
