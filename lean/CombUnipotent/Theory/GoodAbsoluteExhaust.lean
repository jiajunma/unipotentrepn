import CombUnipotent.Theory.GoodDoubleMomentRegion

/-! # Uniform truncation of a completed bilinear integral on bounded sets -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis MeasureTheory Filter Bornology
open scoped Classical Topology

variable {G E V : Type} [MeasurableSpace G] {dg : Measure G}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [PolynormableSpace ℂ E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [PolynormableSpace ℂ V]
    {t : G → ℝ} {η : ℝ} {B : G → Pairing E V} (W : Estimate dg t η B)

/-- A bounded set of each of the two variables is controlled by a single constant. -/
theorem Estimate.bounded {X : Set E} {Y : Set V}
    (hx : IsVonNBounded ℂ X) (hy : IsVonNBounded ℂ Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ X, ∀ y ∈ Y, W.c * W.p x * W.q y ≤ C := by
  obtain ⟨a,ha,f⟩ :=
    (PolynormableSpace.withSeminorms ℂ E).isVonNBounded_iff_seminorm_bounded.mp hx
      ⟨W.p,W.left⟩
  obtain ⟨b,hb,g⟩ :=
    (PolynormableSpace.withSeminorms ℂ V).isVonNBounded_iff_seminorm_bounded.mp hy
      ⟨W.q,W.right⟩
  refine ⟨W.c * a * b,mul_pos (mul_pos W.pos ha) hb,fun x x₁ y y₁ ↦ ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (f x x₁).le W.pos.le) (g y y₁).le
    (apply_nonneg _ _) (mul_pos W.pos ha).le

omit [PolynormableSpace ℂ E] [PolynormableSpace ℂ V] in
/-- No monotonicity, product structure or regular boundary is needed for the cutoffs. -/
theorem Estimate.error (ht : Measurable t) (he : 0 ≤ η)
    {s : Set G} (hs : MeasurableSet s) (r : ℝ) (hr : ∀ g ∉ s, r ≤ t g)
    (x : E) (y : V) (hi : Integrable (fun g ↦ B g x y) dg) :
    ‖(∫ g, B g x y ∂dg) - ∫ g in s, B g x y ∂dg‖ ≤
      Real.exp (-η * r) * (W.c * W.p x * W.q y) := by
  rw [← integral_add_compl hs hi,add_sub_cancel_left]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (W.tail ht he x y r))
  exact setIntegral_mono_set hi.norm.integrableOn
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun g h ↦ hr g h)

include W in
/-- Absolute control on the complement gives uniform convergence in both variables. -/
theorem Estimate.exhaust {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    {s : ι → Set G} (ht : Measurable t) (he : 0 < η)
    (hs : ∀ᶠ i in l, MeasurableSet (s i) ∧ ∀ g ∉ s i, r i ≤ t g)
    (h : Tendsto r l atTop) (hi : ∀ x y, Integrable (fun g ↦ B g x y) dg)
    {X : Set E} {Y : Set V} (hx : IsVonNBounded ℂ X) (hy : IsVonNBounded ℂ Y) :
    TendstoUniformlyOn (fun i z ↦ ∫ g in s i, B g z.1 z.2 ∂dg)
      (fun z ↦ ∫ g, B g z.1 z.2 ∂dg) l (X ×ˢ Y) := by
  obtain ⟨C,_,b⟩ := W.bounded hx hy
  have hlim : Tendsto (fun i ↦ Real.exp (-η * r i) * C) l (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul,neg_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (h.const_mul_atTop he))).mul_const C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hs,hlim.eventually (gt_mem_nhds hε)] with i hs' hlt
  intro z hz
  rw [dist_eq_norm]
  exact ((W.error ht he.le hs'.1 _ hs'.2 z.1 z.2 (hi _ _)).trans
    (mul_le_mul_of_nonneg_left (b _ hz.1 _ hz.2) (Real.exp_pos _).le)).trans_lt hlt

end BMSZ.Theory.GoodAbsolute
