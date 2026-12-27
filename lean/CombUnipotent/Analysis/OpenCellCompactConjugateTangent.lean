import CombUnipotent.Analysis.OpenCellCompactConjugateWord

/-! # Derivatives of conjugated one-parameter subgroups -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixAdjoint
open OneParam
variable {K H : Type*} [Group K] [TopologicalSpace K] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup K] [IsTopologicalGroup H]
  {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Set (ℝ → K)} {Y : Set (ℝ → H)}
  {u : E → H} {T : H →* (W →L[ℝ] W)} {i : K →* H}

variable (hT : Continuous T) (hi : Continuous i) (X : W →L[ℝ] W)

def ad (T : H →* (W →L[ℝ] W)) (i : K →* H) (X : W →L[ℝ] W) :=
  fun k ↦ T (i k) * X * T ((i k)⁻¹)

include hT hi in
omit [IsTopologicalGroup K] [FiniteDimensional ℝ W] in
theorem ad_continuous : Continuous (ad T i X) :=
  ((hT.comp hi).mul continuous_const).mul (hT.comp hi.inv)

include hT hi in
omit [IsTopologicalGroup K] in
theorem ad_diff {p : ℝ → K} (hp : Direction p) :
    DifferentiableAt ℝ (ad T i X ∘ p) 0 := by
  have h := Direction.map i hi hp
  exact (((OneParam.smooth T hT h).differentiable (by simp) (0:ℝ)).mul_const X).mul
    ((OneParam.smooth T hT h.inverse).differentiable (by simp) (0:ℝ))

def path (i : K →* H) (d : ℝ → H) (k : K) (t : ℝ) := i k * d t * (i k)⁻¹

omit [TopologicalSpace K] [IsTopologicalGroup K] [IsTopologicalGroup H] in
theorem path_zero {d : ℝ → H} (hd : Direction d) (k : K) :
    path i d k 0 = 1 := by simp [path,hd.zero]

include hT in
omit [TopologicalSpace K] [IsTopologicalGroup K] [IsTopologicalGroup H] in
theorem path_smooth {d : ℝ → H} (hd : Direction d) (k : K) :
    ContDiff ℝ ∞ (T ∘ path i d k) := by
  simp only [Function.comp_def,path,map_mul]
  exact (contDiff_const.mul (OneParam.smooth T hT hd)).mul contDiff_const

omit [TopologicalSpace K] [IsTopologicalGroup K] [IsTopologicalGroup H] in
omit [TopologicalSpace H] [FiniteDimensional ℝ W] in
theorem path_deriv {d : ℝ → H} (h : HasDerivAt (T ∘ d) X 0) (k : K) :
    HasDerivAt (T ∘ path i d k) (ad T i X k) 0 := by
  simp only [Function.comp_def,path,map_mul]
  exact (h.const_mul _).mul_const _

end MatrixAdjoint

end Compact
end BMSZ.Analysis.OpenCell
