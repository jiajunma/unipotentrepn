import CombUnipotent.LeviExtension.SectionGradingUnit
import CombUnipotent.LeviExtension.StableGradingKernel

/-! # Recover the kernel inclusion from the unit grading relations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule

/-- Recover the kernel inclusion from the unit grading relations. -/
theorem unit_grading_relations
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E))
    (hy : IsNilpotent y)
    (hcover : ClassicalCover s)
    (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ N)
    (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) N)
    (h : ∀ b : unitRing hE s N, ∀ x ∈ covariantModule hE hl (fun h ↦ ρ h⁻¹), b.val • x ∈ covariantModule hE hl (fun h ↦ ρ h⁻¹)) :
    letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N := (Module.isTorsionBySet_annihilator _ _).isScalarTower
    LinearMap.ker ((covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)).baseChange Ω) ≤
      sectionFibreRelations (unitSymbol hE s N) 1 1
        (covariantModule hE hl (fun h ↦ ρ h⁻¹)) h
        (((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) 1 := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  refine (stable_grading_kernel hE Ω hcover hl hc ρ hρ _).mpr ?_
  intro i x
  exact section_grading_unit hE s hs hn y hy
    (covariantModule hE hl (fun h ↦ ρ h⁻¹)) h i x

end BMSZ.Theory.LeviExtension.Effective
