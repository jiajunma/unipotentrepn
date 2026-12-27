import CombUnipotent.Theory.GoodSobolevTopology

/-! # The finite-difference proof of compact skew-adjointness -/

noncomputable section

namespace BMSZ.Theory.GoodSobolev
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell Analysis.OpenCell.Closure Analysis.OpenCell.Compact
open Filter Topology
open scoped InnerProductSpace

variable {E H : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : E →L[ℂ] H)
  {T : E →L[ℂ] E} {p : ℝ → E →L[ℂ] E}
  (h : ∀ t x y, ⟪j (p t x),j (p t y)⟫_ℂ = ⟪j x,j y⟫_ℂ)
  (hc : ∀ x, Continuous fun t ↦ p t x) (hz : ∀ x, p 0 x = x)
  (hd : ∀ x, Tendsto (delta (fun t ↦ p t x)) atTop (𝓝 (T x)))

include h hz in
theorem difference (n : ℕ) (x y : E) :
    ⟪j (p (step n) x),j (delta (fun t ↦ p t y) n)⟫_ℂ =
      -⟪j (delta (fun t ↦ p t x) n),j y⟫_ℂ := by
  simp only [delta,hz,map_smul,map_sub,inner_smul_right,inner_sub_right,inner_smul_left,
    inner_sub_left,h,map_inv₀,Complex.conj_ofReal]
  ring

include h hz hc hd in
theorem skew (x y : E) : ⟪j x,j (T y)⟫_ℂ = -⟪j (T x),j y⟫_ℂ := by
  have ha : Tendsto (fun n ↦ j (p (step n) x)) atTop (𝓝 (j x)) := by
    simpa only [hz,Function.comp_def] using ((j.continuous.comp (hc x)).tendsto 0).comp step_lim
  have hb (z : E) := (j.continuous.tendsto _).comp (hd z)
  apply tendsto_nhds_unique_of_eventuallyEq
    (ha.inner (hb y)) ((hb x).inner (tendsto_const_nhds (x := j y))).neg
  exact Eventually.of_forall fun n ↦ difference j h hz n x y

end BMSZ.Theory.GoodSobolev
