import CombUnipotent.Analysis.OpenCellCompactOneParamDyadic

/-! # Globalizing a continuous germ by repeated doubling -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace OneParam
variable {G : Type*} [Group G] (v : ℝ → G)
  (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), v (z.1+z.2) = v z.1 * v z.2)

include h in
theorem global [TopologicalSpace G] [IsTopologicalGroup G]
    (h₀ : v 0 = 1) (hc : ContinuousAt v 0) :
    ∃ d : ℝ → G, Direction d ∧ d =ᶠ[𝓝 0] v := by
  choose d hd using stabilize v h
  have he : d =ᶠ[𝓝 0] v := by
    filter_upwards [nearby (double v h)] with x hx
    obtain ⟨n,hn⟩ := (hd x).exists
    rw [← hn]
    clear hn
    induction n with
    | zero => simp [piece,part]
    | succ n ih => exact (next v x n (hx _)).trans ih
  have hm (x y : ℝ) : d (x+y) = d x * d y := by
    have hx := shrink x
    have hy := shrink y
    obtain ⟨n,ha,hb,hs,hx',hy'⟩ := ((hd x).and ((hd y).and ((hd (x+y)).and
      (((hx.prodMk_nhds hy).eventually h).and ((hy.prodMk_nhds hx).eventually h))))).exists
    have heq : Commute (v (part x n)) (v (part y n)) := by
      change v (part x n + part y n) = _ at hx'
      change v (part y n + part x n) = _ at hy'
      exact hx'.symm.trans ((congrArg v (add_comm _ _)).trans hy')
    have hs₁ : v (part (x+y) n) = v (part x n) * v (part y n) := by
      rw [show part (x+y) n = part x n + part y n from add_div _ _ _]
      exact hx'
    rw [← ha,← hb,← hs,piece,piece,piece,hs₁,heq.mul_pow]
  have h1 := he.self_of_nhds.trans h₀
  have hcont : ContinuousAt d 0 := hc.congr he.symm
  refine ⟨d,⟨?_,h1,hm⟩,he⟩
  rw [continuous_iff_continuousAt]
  intro x
  have ht : Tendsto (fun y ↦ y-x) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y : ℝ ↦ y-x) by fun_prop).tendsto x
  have htr : Tendsto d (𝓝 0) (𝓝 1) := h1 ▸ hcont.tendsto
  have ht' := (tendsto_const_nhds (x := d x)).mul (htr.comp ht)
  rw [mul_one] at ht'
  exact ht'.congr' (Eventually.of_forall (fun y ↦ by rw [Function.comp_apply,← hm,add_sub_cancel]))
end OneParam
end Compact
end BMSZ.Analysis.OpenCell
