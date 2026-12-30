import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.StableUnitTranslate
import CombUnipotent.LeviExtension.LaurentCoefficientConstant

/-! # Pointwise orbit-algebra scalars preserve fixed Laurent coefficients -/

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
/-- Pointwise orbit-algebra scalars preserve fixed Laurent coefficients. -/
theorem laurent_geometric_scalar (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G), (J.symm (Finsupp.single i f)).val g =
      (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i (f.val g))) :
    ∀ (a : orbitAlgebra s (grading hE)), ∀ (i : ℤ) (f : ↥F),
      a • J.symm (Finsupp.single i f) = J.symm (Finsupp.single i (a • f)) := by
  intro a i f
  apply Subtype.ext
  funext g
  have hsingle (c : ℂ) (n : N) :
      Finsupp.single i (c • n) = c • Finsupp.single i n := by
    ext j
    by_cases h : j = i <;> simp [h]
  have hf : (a • f).val g = a.val g • f.val g := rfl
  change a.val g • (J.symm (Finsupp.single i f)).val g =
    (J.symm (Finsupp.single i (a • f))).val g
  rw [hJ i f g, hJ i (a • f) g, hf, hsingle, map_smul]

end BMSZ.Theory.LeviExtension.Effective
