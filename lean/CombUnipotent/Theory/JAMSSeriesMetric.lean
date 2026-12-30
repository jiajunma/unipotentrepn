import CombUnipotent.Theory.JAMSSeriesIntegral
import CombUnipotent.Theory.JAMSSeriesSums
import CombUnipotent.Theory.JAMSSeriesRadical

/-! # Summing the mixed coefficients -/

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

theorem series_absolute_majorant {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (B :
    ℕ → Positive.Form V) (hp : ∀ n x, Positive.Nonnegative (B n x x)) (hd : CompactRapidDecay (fun
    n (x : V) ↦ (B n x x).re)) :
    ∀ S : Set (V × V), IsCompact S → ∃ f : ℕ → ℝ, Summable f ∧ ∀ (n : ℕ) (z : V × V), z ∈ S → ‖B
      n z.1 z.2‖ ≤ f n := by
  intro S hS
  obtain ⟨f, hf, h⟩ := compact_pair_majorant hd S hS
  exact ⟨f, hf, fun n z hz ↦ (positive_mixed_norm (hp n) z.1 z.2).trans (h n z hz)⟩

theorem series_diagonal_limit {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V)
    (ht : ∀ x y, Summable fun n ↦ B n x y) (P : Positive.Form V) (he : ∀ x y, P x y = seriesPair B
    x y) (x : V) :
    Tendsto (fun n ↦ (levelSum B n x x).re) atTop (𝓝 (P x x).re) := by
  rw [he]
  exact (Complex.continuous_re.tendsto _).comp (level_pair_limit B ht x x)

theorem series_line_polarization {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Action G} {B : Positive.Form X.V} (hp : ∀ x, Positive.Nonnegative (B x x)) (h : ∀ (c : ℝ →
    G), OpenCell.Compact.Direction c → ∀ (t : ℝ) (x : X.V), (B (X.act (c t) x) (X.act (c t) x)).re
    = (B x x).re) :
    FixedOnLines X B := by
  intro c hc t
  exact series_polar_complex (X.act (c t)) (series_polar_real hp (X.act (c t)) (h c hc t))

theorem series_mean_fixed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X :
    Action G} {B : Positive.Form X.V} (hf : FixedOnLines X B) (K : Type) [Group K] [MeasurableSpace
    K] (μ : Measure K) (i : K →* G) (c : ℝ → G) (hc : OpenCell.Compact.Direction c) (t : ℝ) (x y :
    X.V) :
    meanPair μ Set.univ ((operators X).comp i) B (X.act (c t) x) (X.act (c t) y) = meanPair μ
      Set.univ ((operators X).comp i) B x y := by
  exact integral_congr_ae (Eventually.of_forall fun k ↦ series_conjugated_pair hf c hc (i k) t x y)

theorem series_metric_exists {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [FirstCountableTopology V] (B : ℕ → Positive.Form V) (hc : ∀ n, Continuous fun z : V × V ↦ B n
    z.1 z.2) (hp : ∀ n x, Positive.Nonnegative (B n x x)) (hm : ∀ S : Set (V × V), IsCompact S → ∃
    f : ℕ → ℝ, Summable f ∧ ∀ (n : ℕ) (z : V × V), z ∈ S → ‖B n z.1 z.2‖ ≤ f n) (he : ∃ x, 0 < (B 0
    x x).re) :
    (∀ x y, Summable fun n ↦ B n x y) ∧ ∃ P : Positive.Form V, (∀ x y, P x y = seriesPair B x y)
      ∧ Continuous (fun z : V × V ↦ P z.1 z.2) ∧ (∀ x, Positive.Nonnegative (P x x)) ∧ ∃ x, 0 <
      (P x x).re := by
  have ht := series_pointwise_summable B hm
  obtain ⟨P, heq⟩ := mean_pair_form (seriesPair B)
    (series_right_add B ht) (series_right_scalar B) (series_conjugate B hp)
  refine ⟨ht, P, heq, ?_, ?_, ?_⟩
  · simp_rw [heq]
    exact series_compact_continuous B hc hm
  · intro x
    rw [heq]
    exact series_diagonal_nonnegative B hp ht x
  · obtain ⟨x, hx⟩ := he
    exact ⟨x, by rw [heq]; exact series_diagonal_strict B hp ht x hx⟩

end BMSZ.Theory.Paper.JAMS
