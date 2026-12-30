import CombUnipotent.LeviExtension.UnitCoefficientStable
import CombUnipotent.LeviExtension.StableEvaluationOnto
import CombUnipotent.LeviExtension.UnitGradingRelations
import CombUnipotent.LeviExtension.SectionUnitParameter
import CombUnipotent.LeviExtension.SectionUnitResidual
import CombUnipotent.LeviExtension.SectionValueQuotient

/-! # At the unit parameter, evaluation identifies the fibre of covariant sections with the middle fibre -/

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

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- At the unit parameter, evaluation identifies the fibre of covariant sections with the middle fibre. -/
theorem split_unit_symbol_quotient
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E))
    (hy : IsNilpotent y)
    (hcover : ClassicalCover s)
    (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ N)
    (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) N)
    (hgen : ∀ h : H, ∀ (r : middle Q E ≃ₗ[ℂ] middle Q E),
      (∀ x : middle Q E, (r x : V) = (s.rep h.val) x) →
      ∀ (b : Coordinate (middle Q E)) (n : N),
        ρ h⁻¹ ((MvPolynomial.X b : Poly (middle Q E)) • n) =
          (MvPolynomial.X (b.comp r.conj.toLinearMap) : Poly (middle Q E)) • ρ h⁻¹ n) :
    letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N := (Module.isTorsionBySet_annihilator _ _).isScalarTower
    let F := covariantModule hE hl (fun h ↦ ρ h⁻¹)
    let h := unit_coefficient_stable hE s hs (fun h ↦ ρ h⁻¹) hl hgen
    let P := sectionFibreRelations (unitSymbol hE s N) 1 1 F h
      (((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) 1
    ∃ w : ((Ω ⊗[ℂ] ↥F) ⧸ P) ≃ₗ[Ω] ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N y),
      ∀ x : Ω ⊗[ℂ] ↥F, w (P.mkQ x) =
        (middleFibreRelations N y).mkQ ((covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)).baseChange Ω x) := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  let F := covariantModule hE hl (fun h ↦ ρ h⁻¹)
  let h := unit_coefficient_stable hE s hs (fun h ↦ ρ h⁻¹) hl hgen
  let P := sectionFibreRelations (unitSymbol hE s N) 1 1 F h
    (((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) 1
  have he : Function.Surjective
      ((covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)).baseChange Ω) :=
    stable_evaluation_onto hE s hcover hl hc ρ hρ
  have hk : LinearMap.ker
      ((covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)).baseChange Ω) ≤ P :=
    unit_grading_relations hE s hs hn y hy hcover hl hc ρ hρ h
  refine section_value_quotient hE (unitSymbol hE s N) 1 1 F h
    (((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) 1 y
    ((covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)).baseChange Ω) he hk ?_ ?_
  · intro x
    rw [section_unit_parameter (unitSymbol hE s N) 1 F h
      (((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) x]
    simp
  · intro l x
    exact section_unit_residual hE s hs hl (fun h ↦ ρ h⁻¹) h y l x

end BMSZ.Theory.LeviExtension.Effective
