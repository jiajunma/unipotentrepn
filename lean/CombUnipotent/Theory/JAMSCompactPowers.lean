import CombUnipotent.Theory.JAMSCovarianceAction
import CombUnipotent.Theory.JAMSCompactMass

/-! # Uniform estimates on enlarged compact sets -/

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

theorem compact_power_aggregate {ι : Type} [Fintype ι] (a : ℝ) (b : ι → ℝ) {K : ℝ} (hK : 0 ≤ K) {M
    : ℝ} (ha : a ≤ M) (hb : ∀ i, b i ≤ M) :
    2*a+K*(∑ i, b i) ≤ (2+K*(Fintype.card ι:ℝ)) * M := by
  have hh : (∑ i, b i) ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ ↦ hb i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  linarith only [ha, mul_le_mul_of_nonneg_left hh hK]

theorem compact_power_all {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} {d : ℕ} (h :
    CompactPowerBound I d 0) (step : ∀ m, CompactPowerBound I d m → CompactPowerBound I d (m+1)) :
    ∀ m : ℕ, CompactPowerBound I d m := by
  intro m
  induction m with
  | zero => exact h
  | succ m ih => exact step m ih

theorem compact_power_cancel {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} {d : ℕ} (h : ∀ m,
    CompactPowerBound I d m) :
    CompactRapidDecay I := by
  intro m S hS
  obtain ⟨A, ha, hu⟩ := h (m + d) S hS
  refine ⟨A, ha, ?_⟩
  intro n x hx
  rw [pow_zero, mul_one]
  exact covariant_power_shift n d m (hu n x hx)

theorem compact_power_distribute {ι : Type} [Fintype ι] (a : ℝ) (b : ι → ℝ) (n m : ℕ) (K : ℝ) (h :
    ((n:ℝ)+1) * a ≤ 2*a+K*(∑ i, b i)) :
    ((n:ℝ)+1)^(m+1) * a ≤ 2 * (((n:ℝ)+1)^m * a) + K*(∑ i, ((n:ℝ)+1)^m * b i) := by
  rw [← Finset.mul_sum, pow_succ]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ)+1)^m by positivity)
  linarith only [hh]

theorem compact_power_dominated {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} {J : ℕ → V → ℝ} {d
    m : ℕ} (H : CompactPowerBound I d m) {c : ℝ} (hc : 0 < c) (hle : ∀ n x, c * J n x ≤ I n x) :
    CompactPowerBound J d m := by
  intro S hS
  obtain ⟨A, ha, hu⟩ := H S hS
  refine ⟨A / c, by positivity, ?_⟩
  intro n x hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have ht := mul_le_mul_of_nonneg_left (hle n x)
    (show 0 ≤ ((n : ℝ) + 1) ^ m by positivity)
  linarith only [ht, hu n x hx]

theorem compact_power_initial {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} {d : ℕ} (h : ∀ S :
    Set V, IsCompact S → ∃ A : ℝ, 0 ≤ A ∧ ∀ n x, x ∈ S → I n x ≤ A * ((n:ℝ)+1)^d) :
    CompactPowerBound I d 0 := by
  intro S hS
  obtain ⟨A, ha, hu⟩ := h S hS
  refine ⟨A, ha, ?_⟩
  intro n x hx
  simpa only [pow_zero, one_mul] using hu n x hx

theorem compact_rapid_bound {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h : CompactRapidDecay
    I) (m : ℕ) (S : Set V) (hS : IsCompact S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n x, x ∈ S → I n x ≤ A / ((n:ℝ)+1)^m := by
  obtain ⟨A, ha, hu⟩ := h m S hS
  refine ⟨A, ha, ?_⟩
  intro n x hx
  rw [le_div_iff₀ (by positivity), mul_comm]
  simpa only [pow_zero, mul_one] using hu n x hx

theorem compact_rapid_image {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} {U : Type}
    [TopologicalSpace U] (h : CompactRapidDecay I) (Y : U → V) (hY : Continuous Y) :
    CompactRapidDecay (fun n x ↦ I n (Y x)) := by
  intro m S hS
  obtain ⟨A, ha, hu⟩ := h m _ (hS.image hY)
  exact ⟨A, ha, fun n x hx ↦ hu n _ (Set.mem_image_of_mem _ hx)⟩

end BMSZ.Theory.Paper.JAMS
