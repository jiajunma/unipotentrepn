import CombUnipotent.Symmetric.MarkedMonomialLie
import CombUnipotent.Symmetric.MarkedRootAction
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Units of the operator algebra and derivatives of one coordinate -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.Frame
open scoped ContDiff Manifold
attribute [local instance 100] LieRing.ofAssociativeRing

theorem operator_unit_mul {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V]
    (g h : V ≃ₗ[ℂ] V) :
    (g * h).toContinuousLinearEquiv.toUnit =
      g.toContinuousLinearEquiv.toUnit * h.toContinuousLinearEquiv.toUnit := by
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem operator_unit_back {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V]
    (g : V ≃ₗ[ℂ] V) :
    (ContinuousLinearEquiv.unitsEquiv ℂ V g.toContinuousLinearEquiv.toUnit).toLinearEquiv = g := by
  apply LinearEquiv.ext
  intro v
  rfl

theorem operator_unit_forth {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V]
    (g : (V →L[ℂ] V)ˣ) :
    (ContinuousLinearEquiv.unitsEquiv ℂ V g).toLinearEquiv.toContinuousLinearEquiv.toUnit = g := by
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem coordinate_diagonal_zero {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : Basis (Fin n) ℂ V) (i : Fin n) :
    diag B (coordRay i 0) = 1 := by
  rw [coordRay_unit i Complex.exp_zero, map_one]

theorem coordinate_diagonal_add {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : Basis (Fin n) ℂ V) (i : Fin n) (s t : ℂ) :
    diag B (coordRay i (s + t)) = diag B (coordRay i s) * diag B (coordRay i t) := by
  rw [coordRay_add i s t, map_mul]

theorem coordinate_affine_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v P : E) :
    HasDerivAt (fun z : ℂ ↦ v + (Complex.exp z - 1) • P) P 0 := by simpa using ((((Complex.hasDerivAt_exp 0).sub_const 1).smul_const P).const_add v)

theorem coordinate_affine_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (v P : E) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ v + (Complex.exp z - 1) • P) := by
  exact contDiff_const.add (((Complex.contDiff_exp (𝕜 := ℝ)).sub contDiff_const).smul contDiff_const)

theorem coordinate_smooth_into_units {R : Type} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℝ R]
    (p : ℂ → Rˣ) (hp : ContDiff ℝ ∞ (fun z ↦ (p z).val)) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,R) ∞ p := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  rw [contMDiff_iff_contDiff]
  simpa only [Function.comp_def] using hp

theorem coordinate_scalar_entry {V : Type} [AddCommGroup V] [Module ℂ V] (v P : V) (L : Dual ℂ V) :
    HasDerivAt (fun z : ℂ ↦ L (v + (Complex.exp z - 1) • P)) (L P) 0 := by
  simp_rw [map_add, map_smul]
  simpa using ((((Complex.hasDerivAt_exp 0).sub_const 1).smul_const (L P)).const_add (L v))

end BMSZ.Counting.Symmetric.Marked.Cartan
