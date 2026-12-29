import CombUnipotent.Analysis.PositivePeterSeparation
import Mathlib.Topology.UrysohnsLemma

/-!
# A single finite translation kernel detects uniformly controlled coefficients

The size at the identity may vary. Only the size relative to the
coefficient there enters the choice of the kernel.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra
open MeasureTheory Filter Topology OpenCell QuotientDual

variable {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K] (dk : Measure K)
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

theorem compact_detect {U : Set K} (hu : U ∈ 𝓝 1) :
    ∃ κ : K → ℂ, Continuous κ ∧ FiniteKernel κ ∧
      ∀ (f : K → ℂ), Continuous f → ∀ a : ℝ, 0 < a → (∀ k, ‖f k‖ ≤ a) →
        (∀ k ∈ U, a / 2 ≤ (f k).re) → (∫ k, κ k * f k ∂dk) ≠ 0 := by
  obtain ⟨V,hv,ho,h₁⟩ := mem_nhds_iff.mp hu
  obtain ⟨φ,he,hz,hc,hn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1:K))) ho.isClosed_compl
    (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr h₁))
  let M := ∫ g, φ g ∂dk
  have hM : 0 < M := φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
    (fun g ↦ (hn g).1) ((show φ 1 = 1 from he (Set.mem_singleton 1)).trans_ne one_ne_zero)
  let χ : C(K,ℂ) := ⟨fun k ↦ φ k,Complex.continuous_ofReal.comp φ.continuous⟩
  let m := dk.real Set.univ
  have hm : 0 ≤ m := measureReal_nonneg
  let ε := M / 2 / (m+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨κ,hκ,hκ'⟩ := Metric.mem_closure_iff.mp (Kernels.dense_compact K χ) ε hε
  have hκ₀ (k : K) : ‖(φ k : ℂ) - κ k‖ ≤ ε := by
    rw [dist_eq_norm] at hκ'
    exact ((χ-κ).norm_coe_le_norm k).trans hκ'.le
  refine ⟨κ,κ.continuous,hκ,?_⟩
  intro f hf a ha hnorm hpos
  have hl (k : K) : φ k * (a/2) - ε*a ≤ (κ k * f k).re := by
    have ht : φ k * (a/2) ≤ ((φ k : ℂ) * f k).re := by
      rw [Complex.re_ofReal_mul]
      by_cases h : k ∈ V
      · exact mul_le_mul_of_nonneg_left (hpos _ (hv h)) (hn k).1
      rw [show φ k = 0 from hz h,zero_mul,zero_mul]
    have H : (((φ k : ℂ) - κ k) * f k).re ≤ ε*a := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul (hκ₀ k) (hnorm k) (norm_nonneg _) hε.le
    rw [sub_mul,Complex.sub_re] at H
    linarith
  have hi : Integrable (fun k ↦ κ k * f k) dk := (κ.continuous.mul hf).integrable_of_hasCompactSupport
    (μ := dk) (HasCompactSupport.of_compactSpace _)
  have H := integral_mono (((φ.continuous.integrable_of_hasCompactSupport hc).mul_const
    (a/2)).sub (integrable_const (ε*a))) hi.re hl
  simp only [Pi.sub_apply] at H
  rw [integral_sub ((φ.continuous.integrable_of_hasCompactSupport hc).mul_const (a/2))
      (integrable_const (ε*a)),integral_mul_const,integral_const,smul_eq_mul,integral_re hi] at H
  have hl' : m*ε < M/2 := by
    have hh : ε*(m+1) = M/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  intro h
  change M * (a/2) - m * (ε*a) ≤ (∫ k, κ k * f k ∂dk).re at H
  rw [h,Complex.zero_re] at H
  change M * (a/2) - m * (ε*a) ≤ 0 at H
  linarith [mul_lt_mul_of_pos_right hl' ha]

end BMSZ.Analysis.SectionTen.HarishChandra
