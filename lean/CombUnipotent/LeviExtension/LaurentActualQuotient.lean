import CombUnipotent.LeviExtension.LaurentActualIso
import CombUnipotent.LeviExtension.LaurentParameterVanishes
import CombUnipotent.LeviExtension.LaurentActualKernel
import CombUnipotent.LeviExtension.LaurentActualResidual
import CombUnipotent.LeviExtension.LaurentEntrySurjection
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The actual Laurent quotient comparison follows from the generic comparison and its four specialized inputs -/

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
/-- The actual Laurent quotient comparison follows from the generic comparison and its four specialized inputs. -/
theorem laurent_actual_quotient
    (hcover : ClassicalCover s)
    (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ N)
    (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) N) :
    let F := covariantModule hE hl (fun h ↦ ρ h⁻¹);
    ∀ (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
      (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
      (hJ : ∀ (i : ℤ) (f : ↥F) (g : G),
        (J.symm (Finsupp.single i f)).val g =
          (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i (f.val g)))
      (hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M)
      (hx : Mixed.OnSlice hE.adapted.space N)
      (hu : ∀ b : unitRing hE s N, ∀ x ∈ F, b.val • x ∈ F)
      (hn : ∀ z ∈ Symbols.support hE.adapted.space N, IsNilpotent z)
      (c : Ω)
      (hc₀ : c ≠ 0)
      (y : Ω ⊗[ℂ] End ℂ (middle Q E))
      (hy : IsNilpotent y),
      let e := (covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)).baseChange Ω;
      let v := laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c;
      let E₀ := e.comp v;
      let u₀ := c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y;
      let P₀ := sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm u₀ c;
      P₀.map E₀ = middleFibreRelations N y ∧
        ∃ w : ((Ω ⊗[ℂ] ↥M) ⧸ P₀) ≃ₗ[Ω] ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N y),
          ∀ x : Ω ⊗[ℂ] ↥M, w (P₀.mkQ x) = (middleFibreRelations N y).mkQ (E₀ x) := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  dsimp only
  intro M J hJ hm hx hu hn c hc₀ y hy
  let D₀ : H → End ℂ N := fun h ↦ ρ h⁻¹
  let F₀ := covariantModule hE hl D₀
  let e₀ := covariantEvaluation hE hl D₀
  let eb := e₀.baseChange Ω
  let v := laurentSectionEvaluation (M := ↥M) (F := ↥F₀) Ω J c
  let Emap := eb.comp v
  let u₀ := c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y
  let P₀ := sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm u₀ c
  have he : Function.Surjective Emap := by
    exact laurent_entry_surjection (hE := hE) (s := s)
      hcover hl hc ρ hρ M J c
  have hk : LinearMap.ker Emap ≤ P₀ := by
    have hker := laurent_actual_kernel (hE := hE) (s := s) (Ω := Ω)
      hcover hl hc ρ hρ M
    exact hker J hJ hm hx hn c hc₀ y hy
  refine laurent_actual_iso (hE := hE)
    (laurentSymbol hE s N) (T 1) (T (-1)) M hm u₀ c y Emap he hk ?_ ?_
  · intro x
    have h := laurent_parameter_vanishes (hE := hE) (s := s)
      F₀ M J hJ hm c hc₀ eb
    exact h x
  · intro l x
    have h := laurent_actual_residual (hE := hE) (s := s)
      hl D₀ M J hJ hm hx hcover hu l c hc₀ y
    exact h x

end BMSZ.Theory.LeviExtension.Effective
