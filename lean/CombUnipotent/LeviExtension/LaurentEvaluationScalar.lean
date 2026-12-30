import CombUnipotent.LeviExtension.LaurentExtendedScalarValue
import CombUnipotent.LeviExtension.LaurentActionScalar
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # Intertwine scalar multiplication through Laurent section evaluation -/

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
/-- Intertwine scalar multiplication through Laurent section evaluation. -/
theorem laurent_evaluation_scalar
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G),
      (J.symm (Finsupp.single i f)).val g =
        (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i (f.val g)))
    (a : orbitAlgebra s (grading hE))
    (c : Ω) :
    let v := laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c;
    ∀ (x : Ω ⊗[ℂ] ↥M),
      v ((Algebra.lsmul ℂ ℂ ↥M a).baseChange Ω x) =
        (Algebra.lsmul ℂ ℂ ↥F a).baseChange Ω (v x) := by
  dsimp only
  have h := laurent_action_scalar (hE := hE) (s := s) (F := F) (M := M) (J := J) (hJ := hJ) a
  have hv := laurent_extended_scalar_value (M := ↥M) (F := ↥F) (Ω := Ω) (e := J) (T := Algebra.lsmul ℂ ℂ ↥M a) (A := Algebra.lsmul ℂ ℂ ↥F a) (h := h) (c := c)
  simpa only [laurentSectionEvaluation] using hv

end BMSZ.Theory.LeviExtension.Effective
