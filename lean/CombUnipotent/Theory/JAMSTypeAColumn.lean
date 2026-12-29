import CombUnipotent.Theory.JAMSMatrixRealLie
import CombUnipotent.Theory.JAMSExponential
import CombUnipotent.Theory.JAMSRealPair

/-! # The type A tangent inclusion in the full matrix Lie algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology
open scoped Matrix.Norms.Operator

/-- Inclusion of the real tangent into the complex Lie algebra of the zero form. -/
def typeAColumn {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M]
    (T : G →* M) (V : Submodule ℝ M) (hr : ∀ g, T g - T g⁻¹ ∈ V)
    (he : Exponentials T V) {n : ℕ} (r : M →ₗ[ℝ] Mat n) :
    matrixRealLie T V hr he →+ Family.linear.Lie n where
  toFun x := ⟨r x.val, linear_full_matrix _⟩
  map_zero' := Subtype.ext (map_zero r)
  map_add' x y := Subtype.ext (map_add r x.val y.val)

end BMSZ.Theory.Paper.JAMS.Family
