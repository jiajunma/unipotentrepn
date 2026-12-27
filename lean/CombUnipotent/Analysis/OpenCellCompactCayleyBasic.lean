import CombUnipotent.Analysis.OpenCellCompactQuadraticSign

/-! # Normalized Cayley coordinates in finite-dimensional real algebras -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Cayley
open ContinuousLinearMap
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def forward (x : R) := (1 + x) * Ring.inverse (1 - x)
def chart (x : R) := forward ((2:ℝ)⁻¹ • x)
def back (g : R) := (g - 1) * Ring.inverse (g + 1)
def read (g : R) := (2:ℝ) • back g

omit [FiniteDimensional ℝ R] in
theorem chart_zero : chart (0:R) = 1 := by simp [chart,forward]

omit [FiniteDimensional ℝ R] in
theorem read_one : read (1:R) = 0 := by simp [read,back]

theorem derivative (L : E →L[ℝ] R) :
    HasStrictFDerivAt (chart ∘ L) L 0 := by
  have := FiniteDimensional.completeSpace ℝ R
  let l := (2:ℝ)⁻¹ • L
  let f := fun x ↦ 1 + l x
  let g := fun x ↦ 1 - l x
  have df : HasStrictFDerivAt f l 0 := by
    simpa only [zero_add,Pi.add_def] using
      (hasStrictFDerivAt_const (1:R) (0:E) (𝕜 := ℝ)).add l.hasStrictFDerivAt
  have dg : HasStrictFDerivAt g (-l) 0 := by
    simpa only [zero_sub,Pi.sub_def] using
      (hasStrictFDerivAt_const (1:R) (0:E) (𝕜 := ℝ)).sub l.hasStrictFDerivAt
  have hi := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : Rˣ)
  rw [show ((1:Rˣ) : R) = g 0 by simp [g]] at hi
  have hh : HasStrictFDerivAt (Ring.inverse ∘ g) l 0 := by
    apply (hi.comp (f := g) 0 dg).congr_fderiv
    ext x
    simp [ContinuousLinearMap.mulLeftRight_apply]
  apply (df.mul' hh).congr_fderiv
  rw [show f 0 = 1 by simp [f],show (Ring.inverse ∘ g) 0 = 1 by simp [g],
    one_smul,MulOpposite.op_one,one_smul]
  unfold l
  ext x
  rw [add_apply,smul_apply,← _root_.add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]

omit [FiniteDimensional ℝ R] in
theorem chart_read (g : R) (hu : IsUnit (g+1)) (hv : IsUnit (1-back g)) :
    chart (read g) = g := by
  have he : back g * (g+1) = g-1 := by
    rw [back,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]
  have hr : 1+back g = g * (1-back g) := by
    apply hu.mul_right_cancel
    rw [mul_assoc,add_mul,sub_mul,he,one_mul]
    noncomm_ring
  rw [chart,read,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul,
    forward,hr,mul_assoc,Ring.mul_inverse_cancel _ hv,mul_one]
end Cayley
end Compact
end BMSZ.Analysis.OpenCell
