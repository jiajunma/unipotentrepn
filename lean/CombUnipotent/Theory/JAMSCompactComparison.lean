import CombUnipotent.Theory.JAMSCovarianceBounds
import CombUnipotent.Theory.JAMSCompactPowers
import Mathlib.Analysis.PSeries

/-! # From the global mass to local bounds and summable majorants -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory

theorem compact_integral_dominated {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) (w : G → ℝ) (b : G → ℝ) (hb : ∀ g, 0 ≤ b g) (hbC : IntegrableOn b C μ) (hi :
    Integrable (fun g ↦ w g ^ 2 * b g) μ) {c : ℝ} (hc : ∀ g ∈ C, c ≤ w g ^ 2) :
    c * (∫ g in C, b g ∂μ) ≤ ∫ g, w g ^ 2 * b g ∂μ := by
  have hh : Integrable b (μ.restrict C) := hbC
  rw [← integral_const_mul]
  refine le_trans (setIntegral_mono_on (hh.const_mul c) hi.integrableOn hC.measurableSet (fun g hg ↦ mul_le_mul_of_nonneg_right (hc g hg) (hb g))) ?_
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun g ↦ mul_nonneg (sq_nonneg _) (hb g))

theorem compact_rapid_add {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h : CompactRapidDecay I)
    {J : ℕ → V → ℝ} (hj : CompactRapidDecay J) :
    CompactRapidDecay (fun n x ↦ I n x + J n x) := by
  intro m S hS
  obtain ⟨A, ha, hu⟩ := h m S hS
  obtain ⟨B, hb, hv⟩ := hj m S hS
  refine ⟨A + B, add_nonneg ha hb, ?_⟩
  intro n x hx
  rw [mul_add, add_mul]
  exact add_le_add (hu n x hx) (hv n x hx)

theorem compact_rapid_finite_sum {V : Type} [TopologicalSpace V] {ι : Type} [Fintype ι] (I : ι → ℕ
    → V → ℝ) (h : ∀ i, CompactRapidDecay (I i)) :
    CompactRapidDecay (fun n x ↦ ∑ i, I i n x) := by
  intro m S hS
  choose A ha hu using fun i ↦ h i m S hS
  refine ⟨∑ i, A i, Finset.sum_nonneg fun i _ ↦ ha i, ?_⟩
  intro n x hx
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ hu i n x hx

theorem compact_rapid_polynomial {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) (d : ℕ) :
    CompactRapidDecay (fun n x ↦ ((n:ℝ)+1)^d * I n x) := by
  intro m S hS
  obtain ⟨A, ha, hu⟩ := h (m + d) S hS
  refine ⟨A, ha, ?_⟩
  intro n x hx
  rw [← mul_assoc, ← pow_add]
  exact hu n x hx

theorem compact_rapid_scale {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h : CompactRapidDecay
    I) {c : ℝ} (hc : 0 ≤ c) :
    CompactRapidDecay (fun n x ↦ c * I n x) := by
  intro m S hS
  obtain ⟨A, ha, hu⟩ := h m S hS
  refine ⟨c * A, mul_nonneg hc ha, ?_⟩
  intro n x hx
  calc
    ((n : ℝ) + 1) ^ m * (c * I n x) =
        c * (((n : ℝ) + 1) ^ m * I n x) := by ring
    _ ≤ c * (A * ((n : ℝ) + 1) ^ 0) :=
      mul_le_mul_of_nonneg_left (hu n x hx) hc
    _ = c * A * ((n : ℝ) + 1) ^ 0 := by ring

theorem compact_rapid_successor {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) (hp : ∀ n x, 0 ≤ I n x) :
    CompactRapidDecay (fun n x ↦ I (n+1) x) := by
  intro m S hS
  obtain ⟨A, ha, hu⟩ := h m S hS
  refine ⟨A, ha, ?_⟩
  intro n x hx
  simp only [pow_zero, mul_one] at hu ⊢
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hp (n + 1) x)) (hu (n + 1) x hx)
  exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) m

theorem compact_rapid_weighted {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) (m : ℕ) (S : Set V) (hS : IsCompact S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (x : V), x ∈ S → ((n:ℝ)+1)^m * I n x ≤ A / ((n:ℝ)+1)^2 := by
  obtain ⟨A, ha, hu⟩ := h (m + 2) S hS
  refine ⟨A, ha, ?_⟩
  intro n x hx
  have hh := hu n x hx
  rw [pow_add, pow_zero, mul_one] at hh
  rw [le_div_iff₀ (by positivity)]
  have heq :
      ((n : ℝ) + 1) ^ m * I n x * ((n : ℝ) + 1) ^ 2 =
        ((n : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ 2 * I n x := by
    ring
  rw [heq]
  exact hh

theorem compact_weight_minimum {G : Type} [TopologicalSpace G] {C : Set G} (hC : IsCompact C) {w :
    G → ℝ} (hw : Continuous w) (hp : ∀ g, 0 < w g) :
    ∃ c : ℝ, 0 < c ∧ ∀ g ∈ C, c ≤ w g ^ 2 := by
  by_cases hne : C.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hC.exists_isMinOn hne (hw.pow 2).continuousOn
    exact ⟨w x ^ 2, pow_pos (hp x) _, fun g hg ↦ hmin hg⟩
  · exact ⟨1, one_pos, fun g hg ↦ (hne ⟨g, hg⟩).elim⟩

theorem compact_growth_of_initial {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (d : ℕ) (B : V →
    ℝ) (hB : Continuous B) (h : ∀ n : ℕ, ∀ x, I n x ≤ ((n:ℝ)+1)^d * B x) :
    CompactPowerBound I d 0 := by
  apply compact_power_initial
  intro S hS
  obtain ⟨A, hA⟩ := (hS.image hB).bddAbove
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  intro n x hx
  rw [mul_comm]
  exact (h n x).trans (mul_le_mul_of_nonneg_left
    ((hA (Set.mem_image_of_mem B hx)).trans (le_max_left _ _)) (by positivity))

theorem compact_shifted_summable (A : ℝ) :
    Summable (fun n : ℕ ↦ A / ((n:ℝ)+1)^2) := by
  have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
  have h1 := h.comp_injective (show Function.Injective (fun n : ℕ ↦ n + 1) from Nat.succ_injective)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, mul_one_div] using h1.mul_left A

end BMSZ.Theory.Paper.JAMS
