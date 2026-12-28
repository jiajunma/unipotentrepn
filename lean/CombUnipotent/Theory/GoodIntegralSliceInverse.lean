import CombUnipotent.Theory.GoodIntegralSliceCharacter

/-! # Two-sided analytic inverses of exponential words -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  {R : G →* B} {u : E → G}

omit [IsTopologicalGroup G] in
theorem analytic_line (h : Continuous R) {d : ℝ → G} (hd : Direction d) :
    ContDiff ℝ ω (R ∘ d) := by
  obtain ⟨A,hA⟩ := OneParam.exponential (R ∘ d) (h.comp hd.cont)
    (by rw [Function.comp_apply,hd.zero,map_one])
    (fun r t ↦ by rw [Function.comp_apply,hd.add,map_mul]; rfl)
  rw [show R ∘ d = NormedSpace.exp ∘ ContinuousLinearMap.toSpanSingleton ℝ A from funext hA]
  have a : ContDiff ℝ ω (NormedSpace.exp (𝔸 := B)) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp Set.univ from fun _ _ ↦
      NormedSpace.exp_analytic _).contDiff
  exact a.comp (ContinuousLinearMap.toSpanSingleton ℝ A).contDiff

omit [IsTopologicalGroup G] in
theorem analytic_word (h : Continuous R) (hw : Extension.Product {d | Direction d} u) :
    ContDiff ℝ ω (R ∘ u) := by
  induction hw with
  | unit => exact contDiff_const
  | @step u hu d hd hv a ih =>
    simp only [Function.comp_def,map_mul]
    exact ih.mul ((analytic_line h hd).comp a.contDiff)

variable [CompleteSpace E]

omit [IsTopologicalGroup G] [CompleteSpace B] in
/-- An inverse on matrix variables, analytic near one and a two-sided
inverse on the indicated neighborhoods of the group and the parameters. -/
theorem analytic_inverse (S : Extension.MatrixFrame R u) (hR : Continuous R)
    (hu : Continuous u) (h0 : u 0 = 1) (hs : ContDiff ℝ ω (R ∘ u)) :
    ∃ v : B → E, v 1 = 0 ∧ ContDiffAt ℝ ω v 1 ∧
      (∀ᶠ h in 𝓝 1, u (v (R h)) = h) ∧
      (∀ᶠ x in 𝓝 0, v (R (u x)) = x) := by
  let a := S.proj ∘ R
  let f := a ∘ u
  let w := S.tangent.localInverse f S.rank 0
  have hw : ContDiffAt ℝ ω w (f 0) := by
    let U := S.tangent.toOpenPartialHomeomorph f
    have hi : 0 ∈ U.source := S.tangent.mem_toOpenPartialHomeomorph_source
    apply U.contDiffAt_symm (f₀' := S.rank) (U.map_source hi)
    · rw [U.left_inv hi]
      exact S.tangent.hasFDerivAt
    · rw [U.left_inv hi]
      exact (S.proj.contDiff.comp hs).contDiffAt
  have he : f 0 = S.proj 1 := by simp only [f,a,Function.comp_apply,h0,map_one]
  have hz : w (S.proj 1) = 0 := he ▸ S.tangent.localInverse_apply_image
  have hc : ContDiffAt ℝ ω (w ∘ S.proj) 1 :=
    (show ContDiffAt ℝ ω w (S.proj 1) from he ▸ hw).comp _ S.proj.contDiff.contDiffAt
  refine ⟨w ∘ S.proj,hz,hc,?_,S.tangent.eventually_left_inverse⟩
  have ha : Tendsto a (𝓝 1) (𝓝 (f 0)) := by
    rw [he,← map_one R]
    exact S.proj.continuous.continuousAt.comp hR.continuousAt
  obtain ⟨s,hs',hi⟩ := S.local_inj
  have ht : Tendsto (u ∘ w ∘ a) (𝓝 1) (𝓝 1) :=
    (hu.tendsto' _ _ h0).comp (S.tangent.localInverse_tendsto.comp ha)
  filter_upwards [ht hs',hs',ha.eventually S.tangent.eventually_right_inverse]
    with h hu' hh h'
  exact hi hu' hh h'

end Slice

end BMSZ.Theory.GoodIntegral.Directional
