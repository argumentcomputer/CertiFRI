import CryptixProofs.CertiAkita.PairedCompact
import CryptixProofs.CertiAkita.AirExample

/-!
# Honest paired generation and exact size gates

Both responses use the same statement and independently checked rows.
The compact format fits the frame cap for every small source grid with
constant partial blocks, irrespective of the nonce. The bound conditions
on successful challenge search and makes no claim about its runtime.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128 OuterGkr
open Fp128.QuadraticRoot (Point)
open Fp128.QuadraticResponse (active active_small response_bound)
open FirstFold (Setup)

def honestStatement (s : Setup) (g : Grid) (r : Request) (p : Point) : Statement :=
  ⟨commit s g,r.link,p,r.value,QuadraticRoot.opening s g p,QuadraticRoot.partials g p⟩

def honestPacket (s : Setup) (g : Grid) (pre : ByteArray) (r : Request)
    (p : Point) (n : V2.Nonce) : Proof :=
  let x := honestStatement s g r p
  let h := answers blake (x,n)
  ⟨n,pre,matching x h s g,QuadraticResponse.response g (right h)⟩

/-- Exact cap criterion for arbitrary openings, counting the two sparse
response lists separately from their shared images and partials. -/
theorem size_iff (o : Proof) (width : o.pre.size = byteSize 9) :
    (encode o).size < 100000 ↔
      active o.first.z + active o.second ≤
        (if FirstFold.compact o.first.partials then 18 else 5) := by
  rw [size o width, FirstFold.partialSize]
  split <;> omega

theorem accepted_size {H : Oracle 9} {G : Coins} {s : Setup} {ctx : Context}
    {cm : Commitment} {b : ByteArray} (ok : verifyWith H G s ctx cm b = true) :
    ∃ o : Proof, decode? b = some o ∧
      b.size = 77503 + FirstFold.partialSize (FirstFold.compact o.first.partials) +
        (active o.first.z + active o.second) * 1216 ∧
      active o.first.z + active o.second ≤
        (if FirstFold.compact o.first.partials then 18 else 5) := by
  obtain ⟨o,_,_,read,_⟩ := (accepted_iff ..).mp ok
  obtain ⟨⟨width,_,_,bound⟩,eq⟩ := (decode_iff ..).mp read
  exact ⟨o,read,(congrArg ByteArray.size eq.symm).trans (size o width),(size_iff o width).mp bound⟩

variable {s : Setup} {g : Grid} {pre b : ByteArray} {r : Request} {ctx : Context}
  {limit tries : ℕ}

theorem honest_size (s : Setup) (r : Request) (p : Point) (n : V2.Nonce)
    (width : pre.size = byteSize 9) (small : Disclosure.Small g)
    (compact : FirstFold.compact (QuadraticRoot.partials g p) = true) :
    (encode (honestPacket s g pre r p n)).size ≤ 97215 := by
  let h := answers blake (honestStatement s g r p,n)
  rw [size _ width]
  change 77503 + FirstFold.partialSize (FirstFold.compact (QuadraticRoot.partials g p)) +
    (active (QuadraticResponse.response g (left h)) +
     active (QuadraticResponse.response g (right h))) * 1216 ≤ 97215
  rw [compact, show FirstFold.partialSize true = 256 by rfl]
  have := active_small g small (left h)
  have := active_small g small (right h)
  omega

theorem reference_size (s : Setup) (r : Request) (p : Point) (n : V2.Nonce)
    (width : pre.size = byteSize 9) :
    (encode (honestPacket s (grid Example.rows) pre r p n)).size ≤ 97215 :=
  honest_size s r p n width Example.native.1 (reference_compact p)

/-- The branch taken by the actual builder, including the final size
gate, for any correctly sized request point. -/
theorem finish_iff (s : Setup) (g : Grid) (pre : ByteArray) (r : Request)
    (len : r.point.length = 14) (limit : ℕ) (b : ByteArray) :
    let p : Point := ⟨r.point,len⟩
    finish? s (commit s g) g pre r limit = some b ↔
      ∃ n, find? (honestStatement s g r p) limit = some n ∧
        (encode (honestPacket s g pre r p n)).size < 100000 ∧
        encode (honestPacket s g pre r p n) = b := by
  intro p
  rw [finish?, (Point.ofCoords_iff r.point p).mpr rfl]
  change (find? (honestStatement s g r p) limit).bind (fun n =>
    if (encode (honestPacket s g pre r p n)).size < 100000 then
      some (encode (honestPacket s g pre r p n)) else none) = some b ↔ _
  simp only [Option.bind_eq_some_iff,Option.ite_none_right_eq_some,Option.some.injEq]

theorem finish_checked
    (gen : Work.generate? 9 tries ctx (commit s g) (asTrace g) = some (pre,r))
    (done : finish? s (commit s g) g pre r limit = some b) :
    verifyWith Work.challenge blake s ctx (commit s g) b = true := by
  obtain ⟨run,width,len,value⟩ := Work.generate_checked gen
  let p : Point := ⟨r.point,len⟩
  obtain ⟨n,search,bound,eq⟩ := (finish_iff s g pre r len limit b).mp done
  let o := honestPacket s g pre r p n
  let h := answers blake (honestStatement s g r p,n)
  have lv : ∀ i, Sparse.Valid ((left h).get i) := valid _
  have rv : ∀ i, Sparse.Valid ((right h).get i) := valid _
  have fits : Fits o := ⟨width,response_bound g _ lv,response_bound g _ rv,bound⟩
  refine (accepted_iff ..).mpr ⟨o,r,p,(decode_iff ..).mpr ⟨fits,eq⟩,run,rfl,?_⟩
  exact ⟨found search,FirstFold.honest_rows g run value _ lv,
    FirstFold.honest_rows g run value _ rv⟩

/-- A small grid with compact partials cannot fail the size gate after
successful AIR generation and work search. -/
theorem finish_small (small : Disclosure.Small g)
    (gen : Work.generate? 9 tries ctx (commit s g) (asTrace g) = some (pre,r))
    (n : V2.Nonce) :
    let p : Point := ⟨r.point,(Work.generate_checked gen).2.2.1⟩
    FirstFold.compact (QuadraticRoot.partials g p) = true →
    find? (honestStatement s g r p) limit = some n →
    ∃ bs, finish? s (commit s g) g pre r limit = some bs ∧
      bs.size ≤ 97215 ∧ verifyWith Work.challenge blake s ctx (commit s g) bs = true := by
  intro p compact search
  let bs := encode (honestPacket s g pre r p n)
  have width := (Work.generate_checked gen).2.1
  have bound : bs.size ≤ 97215 := honest_size s r p n width small compact
  have done : finish? s (commit s g) g pre r limit = some bs :=
    (finish_iff s g pre r p.size limit bs).mpr
      ⟨n,search,Nat.lt_of_le_of_lt bound (by decide),rfl⟩
  exact ⟨bs,done,bound,finish_checked gen done⟩

/-- The executable fixture pins its own seed and commitment. State
their equalities separately from the generator's two success events. -/
theorem reference_complete (setup : setup? seed = some s)
    (pin : commit s (grid Example.rows) = Example.commitment)
    (gen : Work.generate? 9 tries Example.context Example.commitment
      (asTrace (grid Example.rows)) = some (pre,r)) (n : V2.Nonce) :
    let p : Point := ⟨r.point,(Work.generate_checked gen).2.2.1⟩
    find? (honestStatement s (grid Example.rows) r p) limit = some n →
    ∃ bs, finish? s Example.commitment (grid Example.rows) pre r limit = some bs ∧
      bs.size ≤ 97215 ∧ verify bs = true := by
  intro p search
  rw [← pin] at gen
  obtain ⟨bs,done,bound,ok⟩ := finish_small Example.native.1 gen n (reference_compact p) search
  rw [pin] at done ok
  refine ⟨bs,done,bound,?_⟩
  rw [verify, ite_eq_right (by omega), setup]
  exact ok

end Cryptix.CertiAkita.OuterAir.Paired
