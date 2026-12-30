import CombUnipotent.LeviExtension.RegularOmegaParameter
import CombUnipotent.LeviExtension.GeometricTranslateParameter
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Parameter specialization gives the translate relation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G S U Ω : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    {A : Subalgebra ℂ (G → ℂ)}

/-- Parameter specialization gives the translate relation. -/
theorem geometric_translate_relation
    (u : G → S ⊗[ℂ] End ℂ V) (c d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (x : Ω ⊗[ℂ] End ℂ V) (t : Ω)
    {B : Subalgebra ℂ (G → ℂ)} (χ : B →ₐ[ℂ] Ω)
    (T : G → End ℂ ↥F)
    (hT : ∀ m₀ : ↥F, (fun g ↦ T g m₀) ∈ regular B ↥F)
    (hp : ∀ (g : G) (w : Ω ⊗[ℂ] ↥F),
      ((T g).baseChange Ω)
          (((sectionCoefficientAction u c d F h none).baseChange Ω) w) =
        ((sectionCoefficientAction u c d F h none).baseChange Ω)
          (((T g).baseChange Ω) w))
    (m : Ω ⊗[ℂ] ↥F) :
    ((sectionFibreRelations u c d F h x t).mkQ)
      ((regularOperator (Ω := Ω) (G := G) (U := ↥F) (W := ↥F)
        (regularPointMap χ ↥F) T)
        (((sectionCoefficientAction u c d F h none).baseChange Ω) m - t • m)) = 0 := by
  apply regular_omega_parameter (M := ↥F) (Ω := Ω) (G := G) (A := B)
    χ T hT (sectionFibreRelations u c d F h x t).mkQ
    (((sectionCoefficientAction u c d F h none).baseChange Ω) m - t • m)
  intro g
  exact geometric_translate_parameter u c d F h x t T hp g m

end BMSZ.Theory.LeviExtension.CompactBase
