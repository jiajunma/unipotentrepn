import CombUnipotent.Theory.JAMSSeriesGroup
import CombUnipotent.Theory.JAMSSeriesMeans
import CombUnipotent.Theory.JAMSSeriesMetric
import CombUnipotent.Theory.JAMSSeriesPath

/-! # Averaging on the compact part without losing flow invariance -/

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

theorem series_compact_average {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d)
    [CompactSpace ↥(compactPart (cv,z))] [MeasurableSpace ↥(compactPart (cv,z))] [BorelSpace
    ↥(compactPart (cv,z))] (μ : Measure ↥(compactPart (cv,z))) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] (B : Positive.Form X.V) (hb : Continuous (fun z :
    X.V × X.V ↦ B z.1 z.2)) (hp : (∀ x, Positive.Nonnegative (B x x))) :
    ∃ D : Positive.Form X.V, ∀ x y, D x y = meanPair μ Set.univ ((operators X).comp
      (includeCompact (cv,z))) B x y := by
  exact series_mean_exists μ isCompact_univ ((operators X).comp (includeCompact (cv, z))) (series_compact_orbits ht) hb hp

theorem series_compact_detects {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d)
    [CompactSpace ↥(compactPart (cv,z))] [MeasurableSpace ↥(compactPart (cv,z))] [BorelSpace
    ↥(compactPart (cv,z))] (μ : Measure ↥(compactPart (cv,z))) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] (B : Positive.Form X.V) (hb : Continuous (fun z :
    X.V × X.V ↦ B z.1 z.2)) (hp : (∀ x, Positive.Nonnegative (B x x))) (hx : (∃ x, 0 < (B x x).re))
    (D : Positive.Form X.V) (he : ∀ x y, D x y = meanPair μ Set.univ ((operators X).comp
    (includeCompact (cv,z))) B x y) :
    (∃ x, 0 < (D x x).re) := by
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, ?_⟩
  rw [he x x]
  exact series_mean_strict μ isCompact_univ ((operators X).comp (includeCompact (cv,z)))
    (series_compact_orbits ht) hb hp 1 Filter.univ_mem
    (series_identity_action (X := X) (includeCompact (cv,z))) x hx

theorem series_compact_lines {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} [MeasurableSpace
    ↥(compactPart (cv,z))] (μ : Measure ↥(compactPart (cv,z))) (B : Positive.Form X.V) (hli :
    FixedOnLines X B) (D : Positive.Form X.V) (he : ∀ x y, D x y = meanPair μ Set.univ ((operators
    X).comp (includeCompact (cv,z))) B x y) :
    FixedOnLines X D := by
  intro c hc t x y
  rw [he (X.act (c t) x) (X.act (c t) y), he x y]
  exact series_mean_fixed hli _ μ (includeCompact (cv, z)) c hc t x y

theorem series_compact_regular {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d)
    [CompactSpace ↥(compactPart (cv,z))] [MeasurableSpace ↥(compactPart (cv,z))] [BorelSpace
    ↥(compactPart (cv,z))] (μ : Measure ↥(compactPart (cv,z))) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] (B : Positive.Form X.V) (hb : Continuous (fun z :
    X.V × X.V ↦ B z.1 z.2)) (hp : (∀ x, Positive.Nonnegative (B x x))) (D : Positive.Form X.V) (he
    : ∀ x y, D x y = meanPair μ Set.univ ((operators X).comp (includeCompact (cv,z))) B x y) :
    Continuous (fun z : X.V × X.V ↦ D z.1 z.2) ∧ (∀ x, Positive.Nonnegative (D x x)) := by
  haveI : FirstCountableTopology X.V := ht.2.1
  constructor
  · simp_rw [he]
    exact series_mean_continuous μ isCompact_univ ((operators X).comp (includeCompact (cv, z))) (series_compact_parameter ht) hb
  · intro x
    rw [he]
    exact series_mean_nonnegative μ isCompact_univ ((operators X).comp (includeCompact (cv, z))) (series_compact_orbits ht) hb hp x

end BMSZ.Theory.Paper.JAMS
