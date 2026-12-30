import CombUnipotent.LeviExtension.SectionExtendedOperator
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The translate inclusion follows from the two generator relations -/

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

/-- The translate inclusion follows from the two generator relations. -/
theorem geometric_translate_inclusion
    (u : G → S ⊗[ℂ] End ℂ V)
    (c : S)
    (d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ z ∈ F, b.val • z ∈ F)
    (x : Ω ⊗[ℂ] End ℂ V)
    (t : Ω)
    (y : Ω ⊗[ℂ] End ℂ V)
    (T : End Ω (Ω ⊗[ℂ] ↥F))
    (ha : ∀ m : Ω ⊗[ℂ] ↥F,
      (sectionFibreRelations u c d F h x t).mkQ
        (T (((sectionCoefficientAction u c d F h none).baseChange Ω) m - t • m)) = 0)
    (hb : ∀ (l : Coordinate V) (m : Ω ⊗[ℂ] ↥F),
      (sectionFibreRelations u c d F h x t).mkQ
        (T (((sectionCoefficientAction u c d F h (some l)).baseChange Ω) m - read l y • m)) = 0) :
    (sectionFibreRelations u c d F h y t).map T ≤ sectionFibreRelations u c d F h x t := by
  classical
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F :=
    stable_function_tower _ F h
  letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) :=
    actionExtensionModule Ω _ ↥F
  have hC (i : Option (Coordinate V)) (m : Ω ⊗[ℂ] ↥F) :
      totalCoefficient u c d i • m =
        ((sectionCoefficientAction u c d F h i).baseChange Ω) m := by
    exact section_extended_operator u c d F h i m
  rw [Submodule.map_le_iff_le_comap]
  change Submodule.span Ω
      (Set.range (fun p : Option (Coordinate V) × (Ω ⊗[ℂ] ↥F) =>
        totalCoefficient u c d p.1 • p.2 - totalValue y t p.1 • p.2)) ≤
    (sectionFibreRelations u c d F h x t).comap T
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, m⟩, rfl⟩
  change T (totalCoefficient u c d i • m - totalValue y t i • m) ∈
    sectionFibreRelations u c d F h x t
  cases i with
  | none =>
      have heq :
          totalCoefficient u c d none • m - totalValue y t none • m =
            ((sectionCoefficientAction u c d F h none).baseChange Ω) m - t • m := by
        rw [hC none m]
        rfl
      rw [heq]
      have hmem := LinearMap.mem_ker.mpr (ha m)
      rw [Submodule.ker_mkQ] at hmem
      exact hmem
  | some l =>
      have heq :
          totalCoefficient u c d (some l) • m - totalValue y t (some l) • m =
            ((sectionCoefficientAction u c d F h (some l)).baseChange Ω) m -
              read l y • m := by
        rw [hC (some l) m]
        rfl
      rw [heq]
      have hmem := LinearMap.mem_ker.mpr (hb l m)
      rw [Submodule.ker_mkQ] at hmem
      exact hmem

end BMSZ.Theory.LeviExtension.CompactBase
