import CombUnipotent.Analysis.NativeRallisReductiveFrame
import CombUnipotent.Howe.VariableOrbit

/-! # A Lie chart and the adjoint action of a real group -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]

/-- The group need only be locally represented faithfully. The chart
uses the ordered basis of the real algebra in the matrix realization. -/
structure Model (G R : Type) [Group G] [TopologicalSpace G] [NormedRing R]
    [NormedAlgebra ℝ R] (c : Frame V n) where
  matrix : Module.End ℂ V ≃ₐ[ℝ] R
  chart : Coordinates G R n
  align : ∀ X : c.lie, chart.L (c.a.equivFun X) = matrix X.val

namespace Model

variable {c : Frame V n} (M : Model G R c)

def op : G →* Module.End ℂ V := M.matrix.symm.toMonoidHom.comp M.chart.T

def realAd (g : G) : c.lie →ₗ[ℝ] c.lie :=
  c.a.equivFun.symm.toLinearMap.comp
    ((M.chart.adjoint g).toLinearMap.comp c.a.equivFun.toLinearMap)

theorem coordinates_ad (g : G) (X : c.lie) :
    c.a.equivFun (M.realAd g X) = M.chart.adjoint g (c.a.equivFun X) :=
  c.a.equivFun.apply_symm_apply _

theorem op_matrix (g : G) : M.matrix (M.op g) = M.chart.T g :=
  M.matrix.apply_symm_apply _

theorem ad_matrix (g : G) (X : c.lie) :
    M.matrix (M.realAd g X).val = M.chart.T g * M.matrix X.val * M.chart.T g⁻¹ := by
  rw [← M.align,coordinates_ad,M.chart.adjoint_spec,M.align]

theorem realAd_apply (g : G) (X : c.lie) :
    (M.realAd g X).val = M.op g * X.val * M.op g⁻¹ := by
  apply M.matrix.injective
  rw [ad_matrix,map_mul,map_mul,op_matrix,op_matrix]

theorem ad_one (X : c.lie) : M.realAd 1 X = X := by
  apply Subtype.ext
  rw [realAd_apply,inv_one,map_one,one_mul,mul_one]

theorem ad_mul (g h : G) (X : c.lie) :
    M.realAd (g*h) X = M.realAd g (M.realAd h X) := by
  apply Subtype.ext
  simp only [realAd_apply,map_mul,mul_inv_rev,mul_assoc]

theorem ad_power_zero {X : c.lie} {m : ℕ} (hx : X.val ^ m = 0) (g : G) :
    (M.realAd g X).val ^ m = 0 := by
  have h : SemiconjBy (M.op g) X.val (M.realAd g X).val := by
    show _ * _ = _ * _
    rw [realAd_apply,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  have he := (h.pow_right m).eq
  rw [← mul_one ((M.realAd g X).val ^ m),← map_one M.op,← mul_inv_cancel g,
    map_mul,← mul_assoc,← he,hx,mul_zero,zero_mul]

theorem basis_vector (i : Fin n) : c.a.equivFun (c.a i) = axis i := by
  ext j
  change c.a.repr (c.a i) j = _
  simp [Finsupp.single_apply,axis,Pi.single_apply]

end Model

end BMSZ.Analysis.OpenCell.Reductive
