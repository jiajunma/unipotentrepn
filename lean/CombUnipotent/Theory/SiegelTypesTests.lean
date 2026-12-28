import CombUnipotent.Theory.SiegelBoundaryUpper

/-! # Compact tests on the actual Schwartz oscillator before taking coinvariants -/

noncomputable section

namespace BMSZ.Theory.SiegelTypes
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
open Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

/-- Only the source-compact fixed vectors of the upper oscillator
are tested, with the determinant twist from the original diagram. -/
def Upper : Prop :=
  ∀ (i j : Cases P.s P.xs) (v : Model (P.family.n i)), v ≠ 0 →
    (∀ u : (P.family.S i).native.K, Symplectic.source (P.family.d i).ambient u.val v = v) →
    (∀ a : P.R.native.K, SiegelFrobenius.twisted (P.family.d i) (P.family.χ i) a.val v =
      SiegelFrobenius.weight P.family j a • v) → i = j

/-- The reciprocal series requires two disjointness statements on
each smaller oscillator, both on source-compact fixed vectors. -/
def Smaller (Z : P.family.Residue (Lower P.xs)) : Prop :=
  ∀ (r : Lower P.xs) (v : Model (Z.n r)), v ≠ 0 →
    (∀ u : (Z.H r).native.K, Symplectic.source (Z.d r).ambient u.val v = v) →
    ((∀ j : Lower P.xs,
      (∀ a : P.R.native.K, (Symplectic.target (Z.d r).ambient).act a.val v =
        SiegelResidual.lower Z j a • v) → r = j) ∧
      ∀ i : Cases P.s P.xs, ¬ (∀ a : P.R.native.K, (Symplectic.target (Z.d r).ambient).act a.val v =
        reciprocal (SiegelFrobenius.weight P.family i) a • v))

end BMSZ.Theory.SiegelTypes
