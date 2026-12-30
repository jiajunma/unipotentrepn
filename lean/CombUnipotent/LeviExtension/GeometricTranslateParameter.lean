import CombUnipotent.LeviExtension.SectionPointParameter
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The none-direction translate difference vanishes after quotienting -/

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

/-- The none-direction translate difference vanishes after quotienting. -/
theorem geometric_translate_parameter
    (u : G → S ⊗[ℂ] End ℂ V) (c d : S) (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (x : Ω ⊗[ℂ] End ℂ V) (t : Ω) (T : G → End ℂ ↥F)
    (hp : ∀ (g₀ : G) (m₀ : Ω ⊗[ℂ] ↥F),
      ((T g₀).baseChange Ω) (((sectionCoefficientAction u c d F h none).baseChange Ω) m₀) =
        ((sectionCoefficientAction u c d F h none).baseChange Ω) (((T g₀).baseChange Ω) m₀))
    (g : G) (m : Ω ⊗[ℂ] ↥F) :
    (sectionFibreRelations u c d F h x t).mkQ (((T g).baseChange Ω) (((sectionCoefficientAction u c d F h none).baseChange Ω) m - t • m)) = 0 := by
  have hparam :
      (sectionFibreRelations u c d F h x t).mkQ
          (((sectionCoefficientAction u c d F h none).baseChange Ω)
            (((T g).baseChange Ω) m)) =
        t • (sectionFibreRelations u c d F h x t).mkQ
          (((T g).baseChange Ω) m) := by
    simpa using
      (section_point_parameter u c d F h x t (((T g).baseChange Ω) m))
  rw [map_sub, map_smul, map_sub, map_smul, hp g m, hparam, sub_self]

end BMSZ.Theory.LeviExtension.CompactBase
