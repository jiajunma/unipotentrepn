import CombUnipotent.Theory.JAMSSeriesVelocity
import CombUnipotent.Theory.JAMSSeriesRadical
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # The signed generator, Haar measure and simplicity -/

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

theorem series_identity_action {G : Type} [Group G] {X : Action G} {K : Type} [Group K] (i : K →*
    G) (x : X.V) :
    ((operators X).comp i) 1 x = x := by
  rw [map_one]
  rfl

theorem series_right_measure {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :
    ∃ μ : Measure K, IsFiniteMeasureOnCompacts μ ∧ μ.IsOpenPosMeasure ∧ μ.IsMulRightInvariant := by
  exact ⟨(Measure.haar (G := K)).inv, inferInstance, inferInstance, inferInstance⟩

theorem series_signed_control {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) (c
    : ℝ → Unitary cv z) (hc : OpenCell.Compact.Direction c) (C : Set (Unitary cv z)) (hC :
    IsCompact C) :
    ∃ (A : Signature.Sq (cv,z)) (M : ℝ), formSkew (cv,z) A ∧ WeakFlow (fun t ↦ operators X (c
      t)) (signedAction X d A) ∧ 0 ≤ M ∧ ∀ g ∈ C, formSkew (cv,z) (Signature.projection (cv,z) g
      * A * Signature.projection (cv,z) g⁻¹) ∧ ∀ i j, ‖unitaryColumns cv z (Signature.projection
      (cv,z) g * A * Signature.projection (cv,z) g⁻¹) i j‖ ≤ M := by
  obtain ⟨A, ha, hw⟩ := series_line_generator hd c hc
  obtain ⟨M, hM, hb⟩ := series_conjugate_bound A C hC
  exact ⟨A, M, series_skew_generator c hc A ha, hw, hM,
    fun g hg ↦ ⟨series_skew_conjugate c hc A ha g, hb g hg⟩⟩

theorem series_signed_neighborhood (cv : Bool) (z : Signs) :
    ∃ C : Set (Unitary cv z), IsCompact C ∧ C ∈ 𝓝 1 := by
  haveI : LocallyCompactSpace (Unitary cv z) := signed_group_locally_compact (cv, z)
  exact exists_compact_mem_nhds (1 : Unitary cv z)

end BMSZ.Theory.Paper.JAMS
