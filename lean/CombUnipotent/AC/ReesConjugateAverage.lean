import CombUnipotent.AC.ReesFiniteExpansion
import CombUnipotent.AC.ReesFiniteAverage
import CombUnipotent.AC.ReesVaryingImages
import CombUnipotent.AC.ReesAverageLinear
import CombUnipotent.AC.LocalAction

/-! # The averaged conjugate is defined without a topology on the module
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q}
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {v : G →* End ℂ X} {u : G →* End ℂ Y}
    (hr : Rational s v) (ht : Rational s u) (j : Y →ₗ[ℂ] X)

include hr ht in
theorem conjugate_average (R : Dual ℂ (G → ℂ)) :
    ∃ A : Y →ₗ[ℂ] X, ∀ y, ∀ l : Dual ℂ X, l (A y) = R (fun g ↦ l (v g⁻¹ (j (u g y)))) := by
  let d : G → Y →ₗ[ℂ] X := fun g ↦ (v g⁻¹).comp j
  apply average_linear R (fun g ↦ (d g).comp (u g))
  intro y
  have hy := finite_expansion (fun g ↦ u g y) (Mixed.local_of_rational ht y).1
  have h (z : Y) : ∃ S : Submodule ℂ X, FiniteDimensional ℂ S ∧ ∀ g, d g z ∈ S := by
    obtain ⟨S,hS,hv⟩ := (Mixed.local_of_rational hr (j z)).1
    exact ⟨S,hS,fun g ↦ hv g⁻¹⟩
  exact finite_average R _ (finite_expansion _ (finite_varying _ hy d h))

end BMSZ.AC.Rees
