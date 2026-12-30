import CombUnipotent.Theory.JAMSSeriesMeans
import CombUnipotent.Theory.JAMSSeriesMetric
import CombUnipotent.Theory.JAMSSeriesVelocity

/-! # Convergence of the integrated levels to a continuous form -/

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

theorem series_decay_on_means {G : Type} [Group G] {X : Action G} [MeasurableSpace G] (μ : Measure
    G) (C : Set G) (B : ℕ → Positive.Form X.V) (D : ℕ → Positive.Form X.V) (h : ∀ n x, (D n x x).re
    = orbitIntegral X μ C (B n) x) (hi : CompactRapidDecay (fun n ↦ orbitIntegral X μ C (B n))) :
    CompactRapidDecay (fun n (x : X.V) ↦ (D n x x).re) := by
  simp_rw [h]
  exact hi

theorem series_integrated_levels {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d)
    [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z))
    [IsFiniteMeasureOnCompacts μ] (C : Set (Unitary cv z)) (hC : IsCompact C) (B : ℕ →
    Positive.Form X.V) (hb : ∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2) (hp : ∀ n x,
    Positive.Nonnegative (B n x x)) :
    ∃ D : ℕ → Positive.Form X.V, ∀ n x y, D n x y = meanPair μ C (operators X) (B n) x y := by
  choose D he using (fun n ↦ series_mean_exists μ hC (operators X) ht.2.2.2.1 (hb n) (hp n))
  exact ⟨D, he⟩

theorem series_level_detects {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d)
    [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z))
    [μ.IsHaarMeasure] (C : Set (Unitary cv z)) (hC : IsCompact C) (h1 : C ∈ 𝓝 1) (B : ℕ →
    Positive.Form X.V) (hb : ∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2) (hp : ∀ n x,
    Positive.Nonnegative (B n x x)) (hx : (∃ x, 0 < (B 0 x x).re)) (D : ℕ → Positive.Form X.V) (he
    : ∀ n x y, D n x y = meanPair μ C (operators X) (B n) x y) :
    (∃ x, 0 < (D 0 x x).re) := by
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, ?_⟩
  rw [he]
  exact series_mean_strict μ hC (operators X) ht.2.2.2.1 (hb 0) (hp 0)
    1 h1 (fun v ↦ by rw [map_one]; rfl) x hx

theorem series_level_regular {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d)
    [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z))
    [IsFiniteMeasureOnCompacts μ] (C : Set (Unitary cv z)) (hC : IsCompact C) (B : ℕ →
    Positive.Form X.V) (hb : ∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2) (hp : ∀ n x,
    Positive.Nonnegative (B n x x)) (D : ℕ → Positive.Form X.V) (he : ∀ n x y, D n x y = meanPair μ
    C (operators X) (B n) x y) :
    (∀ n, Continuous (fun z : X.V × X.V ↦ D n z.1 z.2)) ∧ (∀ n x, Positive.Nonnegative (D n x
      x)) := by
  haveI : FirstCountableTopology X.V := ht.2.1
  haveI : LocallyCompactSpace (Unitary cv z) := signed_group_locally_compact (cv, z)
  constructor
  · intro n
    simp_rw [he]
    exact series_mean_continuous μ hC (operators X) (series_unitary_continuous ht) (hb n)
  · intro n x
    rw [he]
    exact series_mean_nonnegative μ hC (operators X) ht.2.2.2.1 (hb n) (hp n) x

theorem series_metric_limit {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [FirstCountableTopology V] (B : ℕ → Positive.Form V) (hc : ∀ n, Continuous fun z : V × V ↦ B n
    z.1 z.2) (hp : ∀ n x, Positive.Nonnegative (B n x x)) (he : ∃ x, 0 < (B 0 x x).re) (hd :
    CompactRapidDecay (fun n (x : V) ↦ (B n x x).re)) :
    ∃ P : Positive.Form V, Continuous (fun z : V × V ↦ P z.1 z.2) ∧ (∀ x, Positive.Nonnegative
      (P x x)) ∧ (∃ x, 0 < (P x x).re) ∧ ∀ x, Tendsto (fun n ↦ (levelSum B n x x).re) atTop (𝓝
      (P x x).re) := by
  have hm := series_absolute_majorant B hp hd
  obtain ⟨ht, P, heq, hcP, hpP, hx⟩ := series_metric_exists B hc hp hm he
  exact ⟨P, hcP, hpP, hx, series_diagonal_limit B ht P heq⟩

end BMSZ.Theory.Paper.JAMS
