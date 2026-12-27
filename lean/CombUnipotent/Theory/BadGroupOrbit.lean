import CombUnipotent.Theory.BadPacket

/-! # The bad factor of Counting (6.19) as its own dual orbit -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Langlands.BadGroup
variable {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s))

/-- Use the same choices of type, partition and signature as (6.19). -/
abbrev kind := BadFactor.kind
abbrev rows := BadFactor.rows
abbrev sign := BadFactor.sign

theorem doubled (xs : DualPart) (s : Kind) (k : ℕ) :
    (rows xs s).count k = 2 * (bad xs s).count k := by
  rw [rows,BadFactor.rows,(glRaw_perm _ _).count_eq]
  simp [two_mul]

theorem sign_eq (xs : DualPart) (s : Kind) :
    sign xs s = (nb xs s, nb xs s + if s = .B then 1 else 0) := by
  cases s <;> rfl

theorem form (xs : DualPart) (s : Kind) :
    Form (rows xs s) (kind s) (sign xs s) := BadFactor.form xs s

include h

theorem orbit : DualOrbit (rows xs s) (root (kind s)) := BadFactor.dual h

theorem blocks :
    good (rows xs s) (kind s) = [] ∧ bad (rows xs s) (kind s) = bad xs s :=
  BadFactor.split h

theorem reduced_sign :
    reduced (rows xs s) (kind s) (sign xs s) = (0, if s = .B then 1 else 0) := by
  rw [BadFactor.residual h]
  cases s <;> rfl

theorem relevant : Relevant (rows xs s) (kind s) (sign xs s) .I :=
  BadFactor.relevant h

end Langlands.BadGroup

end BMSZ.Theory
