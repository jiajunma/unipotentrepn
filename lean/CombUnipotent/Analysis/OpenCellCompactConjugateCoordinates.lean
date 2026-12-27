import CombUnipotent.Analysis.OpenCellCompactConjugateTangent

/-! # Adjoint coordinates from a full-rank product of axes -/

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

variable [CompleteSpace E]

omit [IsTopologicalGroup K] in
theorem coordinates (hT : Continuous T) (hi : Continuous i)
    (hu : Extension.Product Y u) (S : Extension.MatrixFrame T u)
    (hP : ∀ p ∈ P, Direction p) (hY : ∀ d ∈ Y, Direction d) :
    Derivative.Coordinates i P Y := by
  obtain ⟨v,hv,hs,hr⟩ := S.retract hT hu.continuous hu.zero (smooth_word hT hu)
  intro d h
  have hd := hY d h
  let X := deriv (T ∘ d) 0
  have hX : HasDerivAt (T ∘ d) X 0 :=
    ((OneParam.smooth T hT hd).differentiable (by simp) 0).hasDerivAt
  have he (k : K) : (T ∘ path i d k) 0 = 1 := by
    rw [Function.comp_apply,path_zero hd,map_one]
  have hc (k : K) : ContDiffAt ℝ 2 (v ∘ T ∘ path i d k) 0 := by
    have hm : ContDiffAt ℝ 2 v ((T ∘ path i d k) 0) := he k ▸ hs.of_le (by simp)
    exact hm.comp _ ((path_smooth hT hd k).of_le (by simp)).contDiffAt
  choose g hg heq using fun k ↦ patch (hc k)
  let V := fderiv ℝ v 1
  have Vh (k : K) : HasDerivAt (g k) (V (ad T i X k)) 0 := by
    have hm : HasFDerivAt v V ((T ∘ path i d k) 0) := by
      rw [he]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    exact (hm.comp_hasDerivAt 0 (path_deriv X hX k)).congr_of_eventuallyEq (heq k)
  have g0 (k : K) : g k 0 = 0 := by rw [(heq k).eq_of_nhds,Function.comp_apply,he,hv]
  refine ⟨_,product hu g hg g0 (V ∘ ad T i X)
    (V.continuous.comp (ad_continuous hT hi X)) Vh
    (fun p hp ↦ V.differentiableAt.comp _ (ad_diff hT hi X (hP p hp))),?_⟩
  intro k
  have ht : Tendsto (path i d k) (𝓝 0) (𝓝 1) := by
    rw [← path_zero (i := i) hd k]
    exact ((continuous_const.mul hd.cont).mul continuous_const).tendsto _
  filter_upwards [heq k,ht.eventually hr] with t ht hu
  rw [ht]
  exact hu

theorem conjugation {G : Type*} [Group G] [TopologicalSpace G] {j : G →* K}
    {Z : Set (ℝ → G)} (hj : Continuous j) (hZ : ∀ d ∈ Z, Direction d)
    (h : Derivative.Coordinates (MonoidHom.id K) {d | Direction d} {d | Direction d}) :
    Conjugation j Z {d | Direction d} := by
  intro d hd
  obtain ⟨p,hp,he⟩ := h _ (Direction.map j hj (hZ d hd))
  refine ⟨_,inverse hp,fun k ↦ ?_⟩
  simpa only [MonoidHom.id_apply,inv_inv,Function.comp_apply] using he k⁻¹

end MatrixAdjoint

end Compact
end BMSZ.Analysis.OpenCell
