import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A derivative under a compact integral and a translated cutoff -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Filter Topology MeasureTheory

theorem compact_integral_derivative {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (K : Set G)
    (hK : IsCompact K) (F J : ℝ → G → ℝ) (hf : Continuous (Function.uncurry F))
    (hj : Continuous (Function.uncurry J)) (hd : ∀ t g, HasDerivAt (fun s ↦ F s g) (J t g) t)
    (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ g in K, F s g ∂μ) (∫ g in K, J t g ∂μ) t := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_Icc (a := t - 1) (b := t + 1)).prod hK).exists_bound_of_continuousOn
      hj.continuousOn
  have hF (s : ℝ) : Continuous (F s) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hJ (s : ℝ) : Continuous (J s) :=
    hj.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict K) (F := F) (F' := J) (bound := fun _ ↦ M)
    (Icc_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith))
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun s ↦ (hF s).aestronglyMeasurable
  · exact (hF t).continuousOn.integrableOn_compact hK
  · exact (hJ t).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with g hg
    intro s hs
    exact hM (s, g) ⟨hs, hg⟩
  · exact (continuous_const : Continuous (fun _ : G ↦ M)).continuousOn.integrableOn_compact hK
  · exact Filter.Eventually.of_forall fun g s _ ↦ hd s g

theorem compact_difference_bound {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (K : Set G)
    (hK : IsCompact K) (f g a b : G → ℝ) (hf : Continuous f) (hg : Continuous g)
    (ha : Continuous a) (hb : Continuous b) (h0 : ∀ x, x ∉ K → f x = 0 ∧ g x = 0 ∧ a x = 0)
    (t : ℝ) (h : ∀ x, |t⁻¹ * (f x - g x)| ≤ a x + |t| * b x) :
    |t⁻¹ * ((∫ x, f x ∂μ) - ∫ x, g x ∂μ)| ≤ (∫ x, a x ∂μ) + |t| * ∫ x in K, b x ∂μ := by
  have hfi : IntegrableOn f K μ := hf.continuousOn.integrableOn_compact hK
  have hgi : IntegrableOn g K μ := hg.continuousOn.integrableOn_compact hK
  have hai : IntegrableOn a K μ := ha.continuousOn.integrableOn_compact hK
  have hbi : IntegrableOn b K μ := hb.continuousOn.integrableOn_compact hK
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
        (f := f) (fun x hx => (h0 x hx).1),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
        (f := g) (fun x hx => (h0 x hx).2.1),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
        (f := a) (fun x hx => (h0 x hx).2.2),
      ← integral_sub hfi hgi,
      ← integral_const_mul,
      ← integral_const_mul,
      ← integral_add hai (hbi.const_mul |t|),
      ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hai.add (hbi.const_mul |t|))
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact h x

theorem relative_near_zero (C : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), C * |t| ≤ 1 := by
  have h : Continuous (fun t : ℝ => C * |t|) :=
    continuous_const.mul continuous_abs
  have h0 : C * |(0 : ℝ)| < 1 := by simp
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), C * |t| < 1 :=
    h.continuousAt.eventually (gt_mem_nhds h0)
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le

end BMSZ.Theory.Paper.JAMS.Minimal
