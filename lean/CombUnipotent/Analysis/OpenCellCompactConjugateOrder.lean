import CombUnipotent.Analysis.OpenCellCompactConjugateFrame

/-! # Every infinitesimal operator has a first-order expression in spanning axes -/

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
open Derivative Closure
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F] [T2Space F] [FirstCountableTopology F]
  [CompleteSpace F] {ρ : H →* (F →L[ℂ] F)}


omit [IsTopologicalGroup H] in
theorem order_word (hu : Extension.Product Y u) (hw : WeakOn ρ Y)
    {g : ℝ → E} (hg : ContDiff ℝ 2 g) (h0 : g 0 = 0) :
    ∃ A, Order (generators ρ Y) 1 A ∧ Diff ρ (u ∘ g) A := by
  induction hu with
  | unit =>
    refine ⟨0,.zero _,fun x ↦ ?_⟩
    unfold delta
    simp
  | @step u h d hd hy a ih =>
    obtain ⟨A,hA,hf⟩ := ih
    obtain ⟨B,hB⟩ := (hw d hy).derivative
    have hz : (a ∘ g) 0 = 0 := by simp [h0]
    have hm : Diff ρ (d ∘ a ∘ g) (((deriv (a ∘ g) 0 : ℝ) : ℂ) • B) :=
      fun x ↦ axis_chain (σ := ρ) (T := B) (a := a ∘ g) hd (hw d hy) hB
        (a.contDiff.comp hg) hz x
    refine ⟨_,hA.add (.smul _ (Order.generator ⟨d,hy,hB⟩)),hf.mul hm ?_ ?_⟩
    · simp [h0,h.zero]
    · simp [h0,hd.zero]

variable [CompleteSpace E]

theorem order_generator (hT : Continuous T) (hu : Extension.Product Y u)
    (S : Extension.MatrixFrame T u) (hw : WeakOn ρ Y) (A : F →L[ℂ] F)
    (ha : A ∈ generators ρ {d | Direction d}) :
    Order (generators ρ Y) 1 A := by
  obtain ⟨d,hd,hA⟩ := ha
  change Direction d at hd
  obtain ⟨v,hv,hs,hr⟩ := S.retract hT hu.continuous hu.zero (smooth_word hT hu)
  have hc : ContDiffAt ℝ 2 v ((T ∘ d) 0) := by
    rw [Function.comp_apply,hd.zero,map_one]
    exact hs.of_le (by simp)
  obtain ⟨g,hg,he⟩ := patch (hc.comp _ ((OneParam.smooth T hT hd).of_le (by simp)).contDiffAt)
  have hz : g 0 = 0 := by simp only [he.eq_of_nhds,Function.comp_apply,hd.zero,map_one,hv]
  obtain ⟨B,hB,hb⟩ := order_word hu hw hg hz
  have h : u ∘ g =ᶠ[𝓝 0] d := by
    have ht : Tendsto d (𝓝 0) (𝓝 1) := by simpa only [hd.zero] using hd.cont.tendsto 0
    filter_upwards [he,ht.eventually hr] with t h e
    exact (congrArg u h).trans e
  have eq : A = B := by
    ext x
    apply tendsto_nhds_unique (hA x)
    refine (hb x).congr' ?_
    filter_upwards [step_lim.eventually h] with n hn
    unfold delta
    simp only [hn,h.eq_of_nhds]
  exact eq.symm ▸ hB

end MatrixAdjoint

end Compact
end BMSZ.Analysis.OpenCell
