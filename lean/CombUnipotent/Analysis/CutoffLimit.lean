import CombUnipotent.Analysis.Cutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Two integrations and the cutoffs of Construction Lemma 7.7

The compact variable in a right cutoff is the original one. A left cutoff is
evaluated at its image under the compact action. Only the null-set pullback is
needed for this distinction.
-/

noncomputable section
namespace BMSZ.Analysis.Cutoff

open MeasureTheory Filter Function
open scoped Topology

variable {K G : Type*} [MeasurableSpace K] [MeasurableSpace G]
  {dk : Measure K} {dg : Measure G} {φ : G → K → ℝ} {f : G → K → ℂ}

/-- A common majorant supplied before either integration. -/
structure Dominates (dg : Measure G) (dk : Measure K) (φ : G → K → ℝ) (f : G → K → ℂ) : Prop where
  meas : Measurable (uncurry f)
  point : ∀ g k, ‖f g k‖ ≤ φ g k
  inner : ∀ g, Integrable (φ g) dk
  outer : Integrable (fun g ↦ ∫ k, φ g k ∂dk) dg

def average (dg : Measure G) (dk : Measure K) (f : G → K → ℂ) : ℂ :=
  ∫ g, ∫ k, f g k ∂dk ∂dg

theorem Dominates.integrable_at (h : Dominates dg dk φ f) (g : G) : Integrable (f g) dk := by
  have hm : Measurable (f g) := h.meas.comp (measurable_const.prodMk measurable_id)
  exact (h.inner g).mono' hm.aestronglyMeasurable (Eventually.of_forall (h.point g))

theorem Dominates.inner_bound (h : Dominates dg dk φ f) (g : G) :
    ‖∫ k, f g k ∂dk‖ ≤ ∫ k, φ g k ∂dk :=
  norm_integral_le_of_norm_le (h.inner g) (Eventually.of_forall (h.point g))

variable [SFinite dk]

theorem Dominates.integrable_outer (h : Dominates dg dk φ f) :
    Integrable (fun g ↦ ∫ k, f g k ∂dk) dg :=
  h.outer.mono' h.meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    (Eventually.of_forall h.inner_bound)

theorem Dominates.integrable_prod (h : Dominates dg dk φ f) :
    Integrable (uncurry f) (dg.prod dk) := by
  apply (integrable_prod_iff h.meas.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall h.integrable_at, h.outer.mono' ?_ ?_⟩
  · exact h.meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · refine Eventually.of_forall fun g ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    exact integral_mono (h.integrable_at g).norm (h.inner g) (h.point g)

omit [SFinite dk] in
theorem Dominates.average_bound (h : Dominates dg dk φ f) :
    ‖average dg dk f‖ ≤ ∫ g, ∫ k, φ g k ∂dk ∂dg :=
  norm_integral_le_of_norm_le h.outer (Eventually.of_forall h.inner_bound)

variable [TopologicalSpace K] {Ω : Set K}

/-- The properties of the smooth cutoffs used in the proof. Smoothness is only
needed externally to preserve the given space of sections. -/
structure Exhaustion (Ω : Set K) where
  η : ℕ → K → ℝ
  supported : ∀ n, tsupport (η n) ⊆ Ω
  nonneg : ∀ n k, 0 ≤ η n k
  step : ∀ n k, η n k ≤ η (n+1) k
  le_one : ∀ n k, η n k ≤ 1
  reaches : ∀ k ∈ Ω, ∃ n, η n k = 1

omit [MeasurableSpace K] in
theorem Exhaustion.eventually_one (u : Exhaustion Ω) {k : K} (hk : k ∈ Ω) :
    ∀ᶠ n in atTop, u.η n k = 1 := by
  obtain ⟨n,hn⟩ := u.reaches k hk
  have hm : Monotone fun j ↦ u.η j k := monotone_nat_of_le_succ fun j ↦ u.step j k
  exact (eventually_ge_atTop n).mono fun j hj ↦
    (u.le_one j k).antisymm (hn ▸ hm hj)

omit [MeasurableSpace K] in
theorem Exhaustion.support_cut {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (u : Exhaustion Ω) (n : ℕ) {x y : K → E} (he : ∀ k, y k = (u.η n k : ℂ) • x k) :
    tsupport y ⊆ Ω := by
  refine Set.Subset.trans (closure_mono ?_) (u.supported n)
  intro k hk
  exact fun hz ↦ hk (by rw [he,show u.η n k = 0 from hz]; simp)

variable {F : ℕ → G → K → ℂ} {a : G → K → K}

omit [SFinite dk] in
theorem Dominates.cut (h : Dominates dg dk φ f) (u : Exhaustion Ω)
    (hm : ∀ n, Measurable (uncurry (F n)))
    (he : ∀ n g k, F n g k = (u.η n (a g k) : ℂ) * f g k) (n : ℕ) :
    Dominates dg dk φ (F n) := by
  refine ⟨hm n,fun g k ↦ ?_,h.inner,h.outer⟩
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (u.nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (u.le_one _ _)).trans (h.point g k)

omit [SFinite dk] in
theorem Dominates.compact_limit (h : Dominates dg dk φ f) (u : Exhaustion Ω)
    (hΩ : dk Ωᶜ = 0) (ha : ∀ g, QuasiMeasurePreserving (a g) dk dk)
    (hm : ∀ n, Measurable (uncurry (F n)))
    (he : ∀ n g k, F n g k = (u.η n (a g k) : ℂ) * f g k) (g : G) :
    Tendsto (fun n ↦ ∫ k, F n g k ∂dk) atTop (𝓝 (∫ k, f g k ∂dk)) := by
  have hd := h.cut u hm he
  refine tendsto_integral_of_dominated_convergence (φ g)
    (fun n ↦ ((hd n).integrable_at g).aestronglyMeasurable) (h.inner g)
    (fun n ↦ Eventually.of_forall ((hd n).point g)) ?_
  have hk : ∀ᵐ k ∂dk, k ∈ Ω := ae_iff.mpr hΩ
  filter_upwards [(ha g).ae hk] with k hk
  apply tendsto_const_nhds.congr'
  filter_upwards [u.eventually_one hk] with n hn
  simp [he,hn]

/-- Dominated convergence is applied first on the compact group at each fixed g
and then on the outer group using the integral of the same majorant. -/
theorem Dominates.limit (h : Dominates dg dk φ f) (u : Exhaustion Ω)
    (hΩ : dk Ωᶜ = 0) (ha : ∀ g, QuasiMeasurePreserving (a g) dk dk)
    (hm : ∀ n, Measurable (uncurry (F n)))
    (he : ∀ n g k, F n g k = (u.η n (a g k) : ℂ) * f g k) :
    Tendsto (fun n ↦ average dg dk (F n)) atTop (𝓝 (average dg dk f)) := by
  have hd := h.cut u hm he
  exact tendsto_integral_of_dominated_convergence (fun g ↦ ∫ k, φ g k ∂dk)
    (fun n ↦ (hd n).integrable_outer.aestronglyMeasurable) h.outer
    (fun n ↦ Eventually.of_forall (hd n).inner_bound)
    (Eventually.of_forall (h.compact_limit u hΩ ha hm he))

theorem Dominates.zero (h : Dominates dg dk φ f) (u : Exhaustion Ω)
    (hΩ : dk Ωᶜ = 0) (ha : ∀ g, QuasiMeasurePreserving (a g) dk dk)
    (hm : ∀ n, Measurable (uncurry (F n)))
    (he : ∀ n g k, F n g k = (u.η n (a g k) : ℂ) * f g k)
    (hz : ∀ n, average dg dk (F n) = 0) : average dg dk f = 0 := by
  have ht := h.limit u hΩ ha hm he
  simp only [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end BMSZ.Analysis.Cutoff
