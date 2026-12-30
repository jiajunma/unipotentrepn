import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.StableUnitTranslate
import CombUnipotent.LeviExtension.LaurentCoefficientConstant

/-! # The assumed generator property extends to all of M -/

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
/-- The assumed generator property extends to all of M. -/
theorem laurent_covariant_single
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (b : G → punctured (Poly (middle Q E)) N)
    (hb : ∀ (i : ℤ) (f : ↥F), b • (J.symm (Finsupp.single i f)).val ∈ M) :
    ∀ (x : G → laurentValues (Poly (middle Q E)) N), x ∈ M → b • x ∈ M := by
  have A : ∀ p : ℤ →₀ ↥F, b • (J.symm p).val ∈ M := by
    intro p
    refine Finsupp.induction_linear p ?_ ?_ ?_
    · simpa using M.zero_mem
    · intro q r hq hr
      have hsum : (J.symm (q + r)).val = (J.symm q).val + (J.symm r).val := by
        simp [map_add]
      rw [hsum, smul_add]
      exact M.add_mem hq hr
    · intro i f
      exact hb i f
  intro x hx
  let xM : ↥M := ⟨x, hx⟩
  have h := A (J xM)
  have hEq : (J.symm (J xM)).val = x := by
    simp [xM]
  rw [hEq] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
