import CombUnipotent.LeviExtension.SectionGradingIdentity
import CombUnipotent.LeviExtension.WittLaurentRelations
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.ActionExtensionTower

/-! # The recovered Laurent grading entry lies in the section fibre relations -/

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
/-- The recovered Laurent grading entry lies in the section fibre relations. -/
theorem section_grading_laurent
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    {c₀ : Ω} (hc₀ : c₀ ≠ 0)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E)) (hy : IsNilpotent y)
    (F : Submodule (orbitAlgebra s (grading hE))
      (G → laurentValues (Poly (middle Q E)) N))
    (h : ∀ b : laurentRing hE s N, ∀ x ∈ F, b.val • x ∈ F) :
    ∀ (i : V × V) (x : Ω ⊗[ℂ] ↥F),
      ((Algebra.lsmul ℂ ℂ ↥F (orbitPointEntry s (grading hE) i)).baseChange Ω) x ∈
        sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) F h
          (c₀ • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) c₀ := by
  intro i x
  letI : Module (laurentRing hE s N) ↥F := stableFunctionModule _ F h
  have ht₁ := stable_function_tower (laurentRing hE s N) F h
  try dsimp only at ht₁
  letI := ht₁
  letI : Module (laurentRing hE s N) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F
  have ht₂ := action_extension_tower Ω (laurentRing hE s N) ↥F
  try dsimp only at ht₂
  letI := ht₂
  let b := gradingCoefficient hE s hs hn (extension _ N) (extension_zero _ N)
    (parameter_unit _ N) (orbitGradingLinear Q i)
  have hEq := CompactBase.section_grading_identity hE s (laurentRing hE s N) F h i b
    (by intro g; rfl) x
  have hw := witt_laurent_relations hE s hs hn hc₀ y hy (Ω ⊗[ℂ] ↥F)
    (orbitGradingLinear Q i) x
  rw [← hEq]
  exact hw

end BMSZ.Theory.LeviExtension.Effective
