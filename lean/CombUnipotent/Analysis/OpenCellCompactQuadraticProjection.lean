import CombUnipotent.Analysis.OpenCellCompactQuadraticClassical

/-! # The defining action of a covering group in (4.3) -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Symplectic
open BMSZ.Analysis.Symplectic
open scoped InnerProductSpace
variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  (D : Adapted C l) (hd : C.d = -1)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  (e : V ≃ₗ[ℝ] U)

variable {G : Type*} [Group G] (A : G →* (U →L[ℝ] U))

theorem matrix_image (π : G →* C.realGroup) (hπ : Function.Surjective π)
    (hA : ∀ g x, A g (e x) = e ((π g).val x)) :
    Set.range A = classicalImage e C := by
  have he (g) : A g = asReal e (π g).val.toLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    obtain ⟨x,rfl⟩ := e.surjective u
    rw [hA,asReal_apply]
    rfl
  ext X
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨π g,(he g).symm⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨g,rfl⟩ := hπ k
    exact ⟨g,he g⟩

include hd in
theorem matrix_preconnected (hε : C.ε = -1) (π : G →* C.realGroup)
    (hπ : Function.Surjective π) (hA : ∀ g x, A g (e x) = e ((π g).val x)) :
    IsPreconnected (Set.range A) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective e.toLinearMap e.injective
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  rw [matrix_image e A π hπ hA]
  exact classical_connected hd e hε
end Symplectic
end Compact
end BMSZ.Analysis.OpenCell
