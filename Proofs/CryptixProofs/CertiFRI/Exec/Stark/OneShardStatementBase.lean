import CryptixProofs.CertiFRI.Exec.Stark.OneShardField
import CryptixProofs.CertiFRI.Exec.Stark.BaseFieldStatement

/-!
# The statements of one shard with base-field traces

The statements of a batch with base-field tuples and tables (`Exec/Stark/BaseFieldStatement.lean`)
at the bounds of one shard (`oneShardBounds`), as `OneShardStatementHolds`,
`OneShardStatementHoldsField`, `OneShardStatementHoldsPlain` and
`OneShardStatementHoldsFieldPlain` are the statements of a batch at those bounds.

## Contents

* `OneShardStatementHoldsBase`, `OneShardStatementHoldsFieldBase`: every coordinate of every
  tuple has base-field coefficients.
* `OneShardStatementHoldsPlainBase`, `OneShardStatementHoldsFieldPlainBase`: the stage-1 trace of
  every active circuit is a table of base-field elements, equal to the fixed traces on the fixed
  columns, on every row of which every zero of the circuit vanishes over a ring `R` reading the
  base field through `ι`.
* `.holds`: each implies the corresponding statement over the field of the model.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

section Defs

variable (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **The statement of a batch of one shard with base-field tuples**: `BatchStatementHoldsBase`
at the bounds of one shard. -/
def OneShardStatementHoldsBase (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  BatchStatementHoldsBase M sys T (oneShardBounds sys B) pre

/-- **The statement of a batch of one shard with lookup balance in the field and base-field
tuples**: `BatchStatementHoldsFieldBase` at the bounds of one shard. -/
def OneShardStatementHoldsFieldBase (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  BatchStatementHoldsFieldBase M sys T (oneShardBounds sys B) pre

variable {R : Type} [CommRing R]

/-- **The plain statement of a batch of one shard with base-field tables and integer balance**:
`BatchStatementHoldsPlainBase` at the bounds of one shard. -/
def OneShardStatementHoldsPlainBase (ι : F → R) (B : BatchBounds) (pre : BatchPreamble F D) :
    Prop :=
  BatchStatementHoldsPlainBase M sys T ι (oneShardBounds sys B) pre

/-- **The plain statement of a batch of one shard with base-field tables and lookup balance in
the field**: `BatchStatementHoldsFieldPlainBase` at the bounds of one shard. -/
def OneShardStatementHoldsFieldPlainBase (ι : F → R) (B : BatchBounds)
    (pre : BatchPreamble F D) : Prop :=
  BatchStatementHoldsFieldPlainBase M sys T ι (oneShardBounds sys B) pre

end Defs

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F} {B : BatchBounds}
  {pre : BatchPreamble F D}

theorem OneShardStatementHoldsBase.holds (h : OneShardStatementHoldsBase M sys T B pre) :
    OneShardStatementHolds M sys T B pre :=
  BatchStatementHoldsBase.holds h

omit [DecidableEq K] in
theorem OneShardStatementHoldsFieldBase.holds
    (h : OneShardStatementHoldsFieldBase M sys T B pre) :
    OneShardStatementHoldsField M sys T B pre :=
  BatchStatementHoldsFieldBase.holds h

theorem OneShardStatementHoldsPlainBase.holds {R : Type} [CommRing R] {ι : F → R}
    (h : OneShardStatementHoldsPlainBase M sys T ι B pre) :
    OneShardStatementHoldsPlain M sys T B pre :=
  BatchStatementHoldsPlainBase.holds h

omit [DecidableEq K] in
theorem OneShardStatementHoldsFieldPlainBase.holds {R : Type} [CommRing R] {ι : F → R}
    (h : OneShardStatementHoldsFieldPlainBase M sys T ι B pre) :
    OneShardStatementHoldsFieldPlain M sys T B pre :=
  BatchStatementHoldsFieldPlainBase.holds h

end Cryptix.CertiFRI.Exec.Stark
