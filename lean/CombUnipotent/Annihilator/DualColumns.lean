import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Separating an independent finite family by linear forms
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module Polynomial
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

theorem dual_columns {V : Type} [AddCommGroup V] [Module ℂ V] (f : I → V)
  (hf : LinearIndependent ℂ f) :
  ∃ L : V →ₗ[ℂ] (I → ℂ), (Matrix.of fun i j ↦ L (f j) i) = (1 : Matrix I I ℂ) := by
  classical
  let g : (I → ℂ) →ₗ[ℂ] V :=
    { toFun := fun v ↦ ∑ j, v j • f j
      map_add' := by
        intro x y
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp [Finset.smul_sum, mul_smul] }
  have hg : Function.Injective g := by
    intro x y hxy
    have hz : g (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hsum : ∑ j, (x j - y j) • f j = 0 := by
      simpa [g] using hz
    have hc := (Fintype.linearIndependent_iff.mp hf) (fun j ↦ x j - y j) hsum
    funext j
    exact sub_eq_zero.mp (hc j)
  have hg_single (j : I) : g (Pi.single j (1 : ℂ)) = f j := by
    simp [g, Pi.single_apply]
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective g (LinearMap.ker_eq_bot.mpr hg)
  have hLg (v : I → ℂ) : L (g v) = v := by
    have hv := congrArg (fun F : (I → ℂ) →ₗ[ℂ] (I → ℂ) ↦ F v) hL
    simpa [LinearMap.comp_apply] using hv
  have hLf (j : I) : L (f j) = Pi.single j (1 : ℂ) := by
    rw [← hg_single j]
    exact hLg _
  refine ⟨L, ?_⟩
  ext i j
  change L (f j) i = (1 : Matrix I I ℂ) i j
  rw [hLf j, Matrix.one_apply]
  simp [Pi.single_apply]

end BMSZ.Counting.Continuation.AV.StringOperator
