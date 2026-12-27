import CombUnipotent.Analysis.OpenCellSmoothing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Finite-sum approximation in a continuous seminorm

No ambient norm is chosen. On a finite-measure exhaustion we keep only
the simple approximants whose error in the chosen seminorm is at most
the seminorm of the original vector. This handles its null space as well.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Frechet
open MeasureTheory Filter Set
open scoped Topology Classical

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [AddCommGroup E] [Module ℂ E]

/-- A finite sum in the original vector space. The zero fiber contributes
zero even when its measure is infinite. -/
def finiteSum (μ : Measure X) (s : SimpleFunc X E) : E :=
  ∑ y ∈ s.range, (μ.real (s ⁻¹' {y}) : ℂ) • y

variable [TopologicalSpace E] {f : X → E} {p : Seminorm ℂ E}

theorem finiteSum_apply (s : SimpleFunc X E) (hs : μ (Function.support s) < ⊤)
    (L : E →L[ℂ] ℂ) :
    Integrable (fun x ↦ L (s x)) μ ∧ L (finiteSum μ s) = ∫ x, L (s x) ∂μ := by
  let F (y : E) := (s ⁻¹' {y}).indicator (fun _ ↦ L y)
  have hf (y : E) (_ : y ∈ s.range) : Integrable (F y) μ := by
    by_cases h : y = 0
    · subst y
      simp [F]
    apply (integrable_indicator_iff (s.measurableSet_fiber y)).mpr
    exact integrableOn_const (measure_lt_top_mono (show s ⁻¹' {y} ⊆ Function.support s from
      fun x hx hz ↦ h ((show s x = y from hx).symm.trans hz)) hs).ne
  have he (x : X) : L (s x) = ∑ y ∈ s.range, F y x := by
    rw [Finset.sum_eq_single_of_mem (s x) (s.mem_range_self x)]
    · simp [F]
    · intro y _ hy
      simp [F,Ne.symm hy]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hf,?_⟩
  rw [integral_finsetSum _ hf,finiteSum,map_sum]
  apply Finset.sum_congr rfl
  intro y _
  unfold F
  rw [integral_indicator_const _ (s.measurableSet_fiber y),map_smul,Complex.coe_smul]

variable [SigmaFinite μ] [IsTopologicalAddGroup E]

/-- Approximation by a finite-range function with finite-measure support. -/
theorem simple_approx (hf : StronglyMeasurable f) (hp : Continuous p)
    (hi : Integrable (fun x ↦ p (f x)) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : SimpleFunc X E, μ (Function.support s) < ⊤ ∧
      Integrable (fun x ↦ p (s x - f x)) μ ∧ (∫ x, p (s x - f x) ∂μ) < ε := by
  let D (n : ℕ) := spanningSets μ n ∩ {x | p (hf.approx n x - f x) ≤ p (f x)}
  have hd (n : ℕ) : MeasurableSet (D n) :=
    (measurableSet_spanningSets μ n).inter (measurableSet_le
      (hp.comp_stronglyMeasurable ((hf.approx n).stronglyMeasurable.sub hf)).measurable
      (hp.comp_stronglyMeasurable hf).measurable)
  let s (n : ℕ) := (hf.approx n).restrict (D n)
  have hs (n : ℕ) : μ (Function.support (s n)) < ⊤ := by
    apply measure_lt_top_mono _ (measure_spanningSets_lt_top μ n)
    intro x hx
    by_contra hn
    have he : x ∉ D n := fun h ↦ hn h.1
    exact hx (by unfold s; rw [SimpleFunc.restrict_apply _ (hd n),Set.indicator_of_notMem he])
  let e (n : ℕ) (x : X) := p (s n x - f x)
  have hem (n : ℕ) : AEStronglyMeasurable (e n) μ :=
    (hp.comp_stronglyMeasurable ((s n).stronglyMeasurable.sub hf)).aestronglyMeasurable
  have heb (n : ℕ) (x : X) : ‖e n x‖ ≤ p (f x) := by
    unfold e s
    rw [Real.norm_of_nonneg (apply_nonneg _ _),SimpleFunc.restrict_apply _ (hd n)]
    by_cases hx : x ∈ D n
    · rw [Set.indicator_of_mem hx]
      exact hx.2
    · simp [Set.indicator_of_notMem hx]
  have hlim (x : X) : Tendsto (fun n ↦ e n x) atTop (𝓝 0) := by
    by_cases hx : p (f x) = 0
    · have h (n : ℕ) : e n x = 0 := norm_le_zero_iff.mp ((heb n x).trans_eq hx)
      simp [h]
    have ht : Tendsto (fun n ↦ p (hf.approx n x - f x)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hp.tendsto _).comp ((hf.tendsto_approx x).sub_const (f x))
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ n, spanningSets μ n by simp)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop k,ht.eventually (gt_mem_nhds
      (lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hx)))] with n hn hen
    have h : x ∈ D n := ⟨monotone_spanningSets μ hn hk,hen.le⟩
    unfold e s
    rw [SimpleFunc.restrict_apply _ (hd n),Set.indicator_of_mem h]
  have ht := tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ p (f x)) hem hi (fun n ↦ Eventually.of_forall (heb n)) (Eventually.of_forall hlim)
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨s n,hs n,hi.mono' (hem n) (Eventually.of_forall (heb n)),hn⟩

end BMSZ.Analysis.OpenCell.Frechet
