import CombUnipotent.Theory.JAMSCompactSeries

/-! # Uniform majorants and sums of positive forms -/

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
open MeasureTheory Filter Topology

theorem level_pair_limit {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (ht : ∀
    x y, Summable fun n ↦ B n x y) (x y : V) :
    Tendsto (fun n ↦ levelSum B n x y) atTop (𝓝 (seriesPair B x y)) := by
  have hh := (ht x y).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simp only [levelSum, LinearMap.sum_apply]
  exact hh

theorem level_slope_real {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hp : ∀ x,
    Positive.Nonnegative (B x x)) (H : Module.End ℂ V) (x : V) :
    (B (H x) x + B x (H x)).re = 2 * (B x (H x)).re := by
  rw [← Positive.hermitian hp (H x) x, Complex.add_re, Complex.conj_re]
  ring

theorem level_sum_base {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) :
    levelSum B 0 = B 0 := by
  simp [levelSum]

theorem level_sum_next {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (n : ℕ) :
    levelSum B (n+1) = levelSum B n + B (n+1) := by exact Finset.sum_range_succ B (n+1)

theorem level_sum_value {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (n : ℕ)
    (x y : V) :
    levelSum B n x y = ∑ k ∈ Finset.range (n+1), B k x y := by
  simp only [levelSum, LinearMap.sum_apply]

theorem series_compact_continuous {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [FirstCountableTopology V] (B : ℕ → Positive.Form V) (hc : ∀ n, Continuous fun z : V × V ↦ B n
    z.1 z.2) (hm : ∀ S : Set (V × V), IsCompact S → ∃ f : ℕ → ℝ, Summable f ∧ ∀ (n : ℕ) (z : V ×
    V), z ∈ S → ‖B n z.1 z.2‖ ≤ f n) :
    Continuous (fun z : V × V ↦ seriesPair B z.1 z.2) := by
  rw [CompactlyCoherentSpace.isCoherentWith.continuous_iff]
  intro S hS
  obtain ⟨u, hu, hb⟩ := hm S hS
  exact continuousOn_tsum (f := fun n (z : V × V) ↦ B n z.1 z.2)
    (fun n ↦ (hc n).continuousOn) hu hb

theorem series_conjugate {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (hp : ∀
    n x, Positive.Nonnegative (B n x x)) (x y : V) :
    conj (seriesPair B y x) = seriesPair B x y := by
  unfold seriesPair
  rw [Complex.conj_tsum]
  exact tsum_congr fun n ↦ Positive.hermitian (hp n) x y

theorem series_diagonal_nonnegative {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form
    V) (hp : ∀ n x, Positive.Nonnegative (B n x x)) (ht : ∀ x y, Summable fun n ↦ B n x y) (x : V)
    :
    Positive.Nonnegative (seriesPair B x x) := by
  unfold seriesPair Positive.Nonnegative
  rw [Complex.re_tsum (ht x x), Complex.im_tsum (ht x x)]
  constructor
  · exact tsum_nonneg fun n ↦ (hp n x).1
  · simp only [fun n ↦ (hp n x).2, tsum_zero]

theorem series_diagonal_strict {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V)
    (hp : ∀ n x, Positive.Nonnegative (B n x x)) (ht : ∀ x y, Summable fun n ↦ B n x y) (x : V) (hx
    : 0 < (B 0 x x).re) :
    0 < (seriesPair B x x).re := by
  unfold seriesPair
  rw [Complex.re_tsum (ht x x)]
  exact (Complex.hasSum_re (ht x x).hasSum).summable.tsum_pos (fun n ↦ (hp n x).1) 0 hx

theorem series_pointwise_summable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (B
    : ℕ → Positive.Form V) (hm : ∀ S : Set (V × V), IsCompact S → ∃ f : ℕ → ℝ, Summable f ∧ ∀ (n :
    ℕ) (z : V × V), z ∈ S → ‖B n z.1 z.2‖ ≤ f n) (x y : V) :
    Summable (fun n ↦ B n x y) := by
  obtain ⟨f, hf, h⟩ := hm {(x, y)} isCompact_singleton
  exact Summable.of_norm_bounded hf fun n ↦ h n (x, y) (Set.mem_singleton _)

theorem series_right_add {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (ht : ∀
    x y, Summable fun n ↦ B n x y) (x y z : V) :
    seriesPair B x (y+z) = seriesPair B x y + seriesPair B x z := by
  unfold seriesPair
  simp only [map_add]
  exact (ht x y).tsum_add (ht x z)

theorem series_right_scalar {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (x :
    V) (c : ℂ) (y : V) :
    seriesPair B x (c • y) = c * seriesPair B x y := by
  unfold seriesPair
  simp only [map_smul, smul_eq_mul]
  rw [tsum_mul_left]

end BMSZ.Theory.Paper.JAMS
