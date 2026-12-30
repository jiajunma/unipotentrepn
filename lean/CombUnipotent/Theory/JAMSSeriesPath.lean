import CombUnipotent.Theory.JAMSSeriesVelocity
import CombUnipotent.Theory.JAMSSeriesRadical
import CombUnipotent.Theory.JAMSSeriesEstimates
import CombUnipotent.Theory.JAMSSignedVelocity

/-! # Passing from the derivative estimate to invariance -/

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

theorem series_compact_orbits {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (x : X.V)
    :
    Continuous (fun k : ↥(compactPart (cv,z)) ↦ ((operators X).comp (includeCompact (cv,z))) k
      x) := by
  exact (ht.2.2.2.1 x).comp (include_continuous (cv,z))

theorem series_compact_parameter {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) :
    Continuous (fun p : X.V × ↥(compactPart (cv,z)) ↦ ((operators X).comp (includeCompact
      (cv,z))) p.2 p.1) := by exact signed_compact_joint ht

theorem series_flow_limit {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [SeparatingDual ℂ V] (U : ℝ → V →L[ℂ] V) (H : Module.End ℂ V) (h : WeakFlow U H) (hu : ∀ x,
    Continuous (fun t ↦ U t x)) (B : ℕ → Positive.Form V) (hp : ∀ n x, Positive.Nonnegative (B n x
    x)) (hc : ∀ n, Continuous fun z : V × V ↦ B n z.1 z.2) (P : Positive.Form V) (hL : ∀ x, Tendsto
    (fun n ↦ (levelSum B n x x).re) atTop (𝓝 (P x x).re)) (hb : ∀ (t : ℝ) (v : V), ∃ f : ℕ → ℝ,
    Tendsto f atTop (𝓝 0) ∧ ∀ (n : ℕ) (s : ℝ), s ∈ Set.uIcc 0 t → |levelSlope B n H (U s v)| ≤ f n)
    (t : ℝ) (v : V) :
    (P (U t v) (U t v)).re = (P v v).re := by
  obtain ⟨f, hf, hb'⟩ := hb t v
  refine series_equal_limits (t := t) (hL (U t v)) (hL v) hf ?_
  intro n
  have hl := series_mvt_bound (fun s ↦ (levelSum B n (U s v) (U s v)).re)
    (fun s ↦ levelSlope B n H (U s v)) (series_weak_derivative h hu B hp hc n v) t (f n) (hb' n)
  rw [series_weak_initial h B n v] at hl
  exact hl

theorem series_interval_decay {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (B : ℕ
    → Positive.Form V) (U : ℝ → V →L[ℂ] V) (H : Module.End ℂ V) (hu : ∀ x, Continuous (fun t ↦ U t
    x)) (hA : ∀ (S : Set V), IsCompact S → ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ (n : ℕ) (x : V),
    x ∈ S → |levelSlope B n H x| ≤ f n) (t : ℝ) (v : V) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ (n : ℕ) (s : ℝ), s ∈ Set.uIcc 0 t → |levelSlope B n H
      (U s v)| ≤ f n := by
  obtain ⟨f, hf, hb⟩ := hA _ (isCompact_uIcc.image (hu v) : IsCompact ((fun s ↦ U s v) '' Set.uIcc 0 t))
  exact ⟨f, hf, fun n s hs ↦ hb n _ (Set.mem_image_of_mem _ hs)⟩

theorem series_slope_decay {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (B : ℕ →
    Positive.Form V) (H : Module.End ℂ V) (I : ℕ → V → ℝ) (hp : ∀ n x, 0 ≤ I n x) (hi :
    CompactRapidDecay I) (d : ℝ) (hd : 0 ≤ d) (hb : ∀ n x, |levelSlope B n H x| ≤ d * (((n:ℝ)+1)^2
    * (I n x + I (n+1) x))) (S : Set V) (hS : IsCompact S) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ (n : ℕ) (x : V), x ∈ S → |levelSlope B n H x| ≤ f n
      := by
  obtain ⟨f, hf, hu⟩ := series_boundary_vanishes I hp hi hd S hS
  exact ⟨f, hf, fun n x hx ↦ (hb n x).trans (hu n x hx)⟩

end BMSZ.Theory.Paper.JAMS
