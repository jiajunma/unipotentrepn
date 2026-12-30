import CombUnipotent.LeviExtension.SectionExtendedOperator
import CombUnipotent.LeviExtension.SectionPointGenerator
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The generator at some l vanishes under the quotient map -/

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

/-- The generator at some l vanishes under the quotient map. -/
theorem section_point_entry
    (u : G → S ⊗[ℂ] End ℂ V) (c : S) (d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (x : Ω ⊗[ℂ] End ℂ V) (t : Ω) (l : Coordinate V)
    (m : Ω ⊗[ℂ] ↥F) :
    letI : Module (target u c d) ↥F := stableFunctionModule _ F h;
    letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h;
    letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F;
    (sectionFibreRelations u c d F h x t).mkQ
        ((sectionCoefficientAction u c d F h (some l)).baseChange Ω m) =
      read l x • (sectionFibreRelations u c d F h x t).mkQ m := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F
  have hmem := section_point_generator u c d F h x t (some l) m
  have hval : totalValue x t (some l) = read l x := by
    rfl
  rw [hval] at hmem
  have hzero :
      (sectionFibreRelations u c d F h x t).mkQ
          ((sectionCoefficientAction u c d F h (some l)).baseChange Ω m -
            read l x • m) = 0 := by
    have hker :
        ((sectionCoefficientAction u c d F h (some l)).baseChange Ω m -
            read l x • m) ∈
          LinearMap.ker (sectionFibreRelations u c d F h x t).mkQ := by
      rw [Submodule.ker_mkQ]
      exact hmem
    change (sectionFibreRelations u c d F h x t).mkQ
        ((sectionCoefficientAction u c d F h (some l)).baseChange Ω m -
          read l x • m) = 0 at hker
    exact hker
  rw [map_sub, map_smul] at hzero
  exact sub_eq_zero.mp hzero

end BMSZ.Theory.LeviExtension.CompactBase
