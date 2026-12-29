import CombUnipotent.Analytic.FamilyGeneration
import CombUnipotent.Analytic.FamilySupported
import CombUnipotent.Analytic.GradingEquivalence

/-! # Single-coordinate generators of the product grading -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_single_generator {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (p :
    FamilyAlgebra n) {v : Matrix (Fin (n i)) (Fin (n i)) ℂ} (hv : ⁅p i,v⁆ = 0 ∨ ⁅p i,v⁆ = (2 : ℂ)
    • v ∨ ⁅p i,v⁆ = (-2 : ℂ) • v) :
    (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) v ∈ threeWeightSpan p := by
  exact family_span_supported i p (by
    unfold threeWeightSpan
    apply LieSubalgebra.subset_lieSpan
    exact hv)

end BMSZ.Counting.Analytic
