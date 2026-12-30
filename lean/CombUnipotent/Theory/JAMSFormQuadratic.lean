import CombUnipotent.Theory.JAMSUnitContractions

/-! # The trace contraction in the orthogonal and symplectic enveloping algebras -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

/-- Send the skew part of a matrix to the enveloping algebra. -/
def skewLift {f : Family} {n : ℕ} (hc : classicalSize f n) : Mat n →ₗ[ℂ] f.U n :=
  (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n).toLinearMap.comp (matrixSkew hc)

/-- The trace contraction over ordered pairs in the defining space. -/
def formQuadratic {f : Family} {n : ℕ} (hc : classicalSize f n) : f.U n :=
  ∑ i : Fin n, ∑ j : Fin n,
    skewLift hc (Matrix.single i j 1) * skewLift hc (Matrix.single j i 1)

end BMSZ.Theory.Paper.JAMS.Family
