import CombUnipotent.LeviExtension.UnitCoefficientStable
import CombUnipotent.LeviExtension.LaurentCovariantCoefficients
import CombUnipotent.LeviExtension.LaurentCovariantStable
import CombUnipotent.LeviExtension.LaurentActualQuotient
import CombUnipotent.LeviExtension.LaurentEvaluationComposition
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The full relation image and quotient comparison for the split Laurent symbol -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The full relation image and quotient comparison for the split Laurent symbol -/
theorem split_symbol_quotient
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (c : Ω) (hc₀ : c ≠ 0)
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
    let D : H → End ℂ N := fun h ↦ ρ h⁻¹
    let F := covariantModule hE hl D
    let M := covariantModule hE hl
      (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
    ∃ (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F)),
      (∀ (i : ℤ) (f : ↥F) (g : G),
        (J.symm (Finsupp.single i f)).val g =
          (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
            (Finsupp.single i (f.val g))) ∧
      ∃ hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M,
        let P := sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm
          (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) c
        let v := laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c
        let E₀ := ((covariantEvaluation hE hl D).baseChange Ω).comp v
        P.map E₀ = middleFibreRelations N y ∧
          ∃ w : ((Ω ⊗[ℂ] ↥M) ⧸ P) ≃ₗ[Ω] ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N y),
            (∀ x : Ω ⊗[ℂ] ↥M, w (P.mkQ x) = (middleFibreRelations N y).mkQ (E₀ x)) ∧
            (∀ (z : Ω) (i : ℤ) (f : ↥F),
              w (P.mkQ (z ⊗ₜ[ℂ] J.symm (Finsupp.single i f))) =
                (middleFibreRelations N y).mkQ (c ^ i • (z ⊗ₜ[ℂ] f.val 1))) := by
  classical
  dsimp only
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  let D : H → End ℂ N := fun h ↦ ρ h⁻¹
  let F := covariantModule hE hl D
  let M := covariantModule hE hl
    (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
  have hu : ∀ b : unitRing hE s N, ∀ x ∈ F, b.val • x ∈ F :=
    unit_coefficient_stable hE s hs D hl hgen
  obtain ⟨J, hJglobal, hJ⟩ :=
    laurent_covariant_coefficients hE s hl D
  have hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M :=
    laurent_covariant_stable hE s F M J hJ hs hcover hu
  refine ⟨J, hJ, hm, ?_⟩
  obtain ⟨hmap, w, hw⟩ :=
    laurent_actual_quotient (Ω := Ω) hE s hcover hl hc ρ hρ M J hJ hm hs hu hn c hc₀ y hy
  refine ⟨hmap, w, hw, ?_⟩
  intro z i f
  exact (hw (z ⊗ₜ[ℂ] J.symm (Finsupp.single i f))).trans
    (congrArg (middleFibreRelations N y).mkQ
      (laurent_evaluation_composition (Ω := Ω) hE s hl D M J c z i f))

end BMSZ.Theory.LeviExtension.CompactBase
