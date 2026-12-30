import CombUnipotent.Theory.JAMSCompactComparison

/-! # Weighted comparison and local series bounds -/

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

theorem compact_growth_majorized {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} {J : ℕ → V → ℝ} (d
    : ℕ) (B : V → ℝ) (hB : Continuous B) (h : ∀ n : ℕ, ∀ x, I n x ≤ ((n:ℝ)+1)^d * B x) (hc : ∃ c :
    ℝ, 0 < c ∧ ∀ n x, c * J n x ≤ I n x) :
    CompactPowerBound J d 0 := by
  obtain ⟨c, hc, hj⟩ := hc
  exact compact_power_dominated (compact_growth_of_initial d B hB h) hc hj

theorem compact_rapid_diagonal_series {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) (hp : ∀ n x, 0 ≤ I n x) (x : V) :
    Summable (fun n ↦ I n x) := by
  obtain ⟨A, _, hu⟩ := compact_rapid_bound h 2 {x} isCompact_singleton
  exact Summable.of_nonneg_of_le (fun n ↦ hp n x) (fun n ↦ hu n x (Set.mem_singleton _)) (compact_shifted_summable A)

theorem compact_rapid_entries {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) {ι : Type} [Fintype ι] (Y : ι → V → V) (hY : ∀ i, Continuous (Y i)) :
    CompactRapidDecay (fun n x ↦ ∑ i, I n (Y i x)) := by
  exact compact_rapid_finite_sum (fun i n x ↦ I n (Y i x)) (fun i ↦ compact_rapid_image h (Y i) (hY i))

theorem compact_rapid_majorant {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) (S : Set V) (hS : IsCompact S) :
    ∃ f : ℕ → ℝ, Summable f ∧ ∀ (n : ℕ) (x : V), x ∈ S → I n x ≤ f n := by
  obtain ⟨A, _, hu⟩ := compact_rapid_bound h 2 S hS
  exact ⟨_, compact_shifted_summable A, hu⟩

theorem compact_rapid_pair {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h : CompactRapidDecay
    I) (hp : ∀ n x, 0 ≤ I n x) :
    CompactRapidDecay (fun n x ↦ I n x + I (n+1) x) := by
  exact compact_rapid_add h (compact_rapid_successor h hp)

theorem compact_rapid_two_vectors {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) :
    CompactRapidDecay (fun n (z : V × V) ↦ I n z.1 + I n z.2) := by
  exact compact_rapid_add (compact_rapid_image h Prod.fst continuous_fst) (compact_rapid_image h Prod.snd continuous_snd)

theorem compact_rapid_vanishing {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) (m : ℕ) (S : Set V) (hS : IsCompact S) :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧ ∀ (n : ℕ) (x : V), x ∈ S → ((n:ℝ)+1)^m
      * I n x ≤ f n := by
  obtain ⟨A, _, hu⟩ := compact_rapid_weighted h m S hS
  exact ⟨_, (compact_shifted_summable A).tendsto_atTop_zero, hu⟩

theorem compact_rapid_weighted_entries {V : Type} [TopologicalSpace V] {I : ℕ → V → ℝ} (h :
    CompactRapidDecay I) {ι : Type} [Fintype ι] (Y : ι → V → V) (hY : ∀ i, Continuous (Y i)) (m :
    ℕ) {c : ℝ} (hc : 0 ≤ c) :
    CompactRapidDecay (fun n x ↦ c * (((n:ℝ)+1)^m * ∑ i, I n (Y i x))) := by
  apply compact_rapid_scale _ hc
  apply compact_rapid_polynomial _ m
  exact compact_rapid_finite_sum (fun i n x ↦ I n (Y i x)) (fun i ↦ compact_rapid_image h (Y i) (hY i))

theorem compact_weight_polynomial {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) {X : Action G} (ho : ∀ v, Continuous fun g ↦ X.act g v) (B : ℕ → Positive.Form
    X.V) (hb : ∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2) (hp : ∀ n x, Positive.Nonnegative
    (B n x x)) {w : G → ℝ} (hw : Continuous w) (hwpos : ∀ g, 0 < w g) (hi : ∀ n x, Integrable (fun
    g ↦ w g ^ 2 * (B n (X.act g x) (X.act g x)).re) μ) (D : ℕ) (h : CompactPowerBound (fun n x ↦ ∫
    g, w g ^ 2 * (B n (X.act g x) (X.act g x)).re ∂μ) D 0) :
    CompactPowerBound (fun n ↦ orbitIntegral X μ C (B n)) D 0 := by
  obtain ⟨c, hc, hs⟩ := compact_weight_minimum hC hw hwpos
  apply compact_power_dominated h hc
  intro n x
  exact compact_integral_dominated μ hC w (fun g ↦ (B n (X.act g x) (X.act g x)).re)
    (fun g ↦ (hp n _).1) (covariant_orbit_integrable μ hC ho (hb n) x) (hi n x) hs

theorem compact_weight_transfer {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) {X : Action G} (ho : ∀ v, Continuous fun g ↦ X.act g v) (B : ℕ → Positive.Form
    X.V) (hb : ∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2) (hp : ∀ n x, Positive.Nonnegative
    (B n x x)) {w : G → ℝ} (hw : Continuous w) (hwpos : ∀ g, 0 < w g) (hi : ∀ n x, Integrable (fun
    g ↦ w g ^ 2 * (B n (X.act g x) (X.act g x)).re) μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n x, c * orbitIntegral X μ C (B n) x ≤ (∫ g, w g ^ 2 * (B n (X.act g x)
      (X.act g x)).re ∂μ) := by
  obtain ⟨c, hc, hs⟩ := compact_weight_minimum hC hw hwpos
  refine ⟨c, hc, ?_⟩
  intro n x
  exact compact_integral_dominated μ hC w (fun g ↦ (B n (X.act g x) (X.act g x)).re)
    (fun g ↦ (hp n _).1) (covariant_orbit_integrable μ hC ho (hb n) x) (hi n x) hs

end BMSZ.Theory.Paper.JAMS
