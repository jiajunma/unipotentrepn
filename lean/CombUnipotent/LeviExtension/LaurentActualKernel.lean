import CombUnipotent.LeviExtension.StableGradingKernel
import CombUnipotent.LeviExtension.StableEvaluationKernel
import CombUnipotent.LeviExtension.LaurentEvaluationParameterKernel
import CombUnipotent.LeviExtension.LaurentGradingRelations
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # Chain the parameter and grading kernel inclusions -/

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
open LaurentPolynomial

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Chain the parameter and grading kernel inclusions. -/
theorem laurent_actual_kernel
    (hcover : ClassicalCover s)
    (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ N)
    (hρ : ∀ (u : N), (fun (h : H) ↦ ρ h u) ∈ regular (leviRing s H) N)
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N)) :
    let F₀ := covariantModule hE hl (fun (h : H) ↦ ρ h⁻¹)
    ∀ (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F₀))
      (hJ : ∀ (i : ℤ) (f : ↥F₀) (g : G), (J.symm (Finsupp.single i f)).val g = (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i (f.val g)))
      (hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M)
      (hx : Mixed.OnSlice hE.adapted.space N)
      (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
      (c : Ω)
      (hc₀ : c ≠ 0)
      (y : Ω ⊗[ℂ] End ℂ (middle Q E))
      (hy : IsNilpotent y),
    let e₀ := covariantEvaluation hE hl (fun (h : H) ↦ ρ h⁻¹)
    let e := e₀.baseChange Ω
    let v := laurentSectionEvaluation (M := ↥M) (F := ↥F₀) Ω J c
    let u₀ := c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y
    let P := sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm u₀ c
    LinearMap.ker (e.comp v) ≤ P := by
  intro F₀ J hJ hm hx hn c hc₀ y hy e₀ e v u₀ P
  have hker_v : LinearMap.ker v ≤ P := by
    exact laurent_evaluation_parameter_kernel (hE := hE) (s := s)
      F₀ M J hJ hm u₀ c hc₀
  have hker_e : LinearMap.ker e ≤ P.map v := by
    have hsg := stable_grading_kernel (hE := hE) (s := s)
      (Ω := Ω) (U := N) hcover hl hc ρ hρ
    apply (hsg (P.map v)).mpr
    intro i x
    exact laurent_grading_relations (hE := hE) (s := s)
      F₀ M J hJ hm hx hn c hc₀ y hy i x
  exact stable_evaluation_kernel (v := v) (e := e) (P := P) hker_e hker_v

end BMSZ.Theory.LeviExtension.Effective
