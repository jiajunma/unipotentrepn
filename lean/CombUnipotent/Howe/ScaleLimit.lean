import CombUnipotent.Howe.TraceWindow
import CombUnipotent.Howe.ScaleFailure
import CombUnipotent.Howe.SmoothKernel

/-!
# Scalar and seminorm limits at a bad sequence of scales

All tests use a common ultrafilter refining the positive integer tail.
The bounds are uniform in the vectors on the unit sphere of the chosen
seminorm. The auxiliary scalar functionals need no equicontinuity beyond
the common seminorm bound.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open MeasureTheory Filter Topology Analysis.OpenCell.Frechet
open scoped SchwartzMap LineDeriv

abbrev along : Filter ℕ := (Filter.hyperfilter ℕ).toFilter

theorem bounded_limit {X : Type} [NormedAddCommGroup X] [ProperSpace X]
    (u : ℕ → X) {C : ℝ} (hu : ∀ i, ‖u i‖ ≤ C) : ∃ x, Tendsto u along (𝓝 x) := by
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0:X) C).ultrafilter_le_nhds'
    ((Filter.hyperfilter ℕ).map u) (by
      change ∀ᶠ i in along, u i ∈ Metric.closedBall (0:X) C
      exact .of_forall fun i ↦ by simpa using hu i)
  exact ⟨x, hx⟩

variable {G B E F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} {c : Coordinates G B n}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}
  (hs : ∀ x, Continuous fun g ↦ π g x)

variable (c) (q : Controlled π) {r : ℕ → ℝ} {v : ℕ → E}

theorem scalar_limit (r : ℕ → ℝ) (hv : ∀ i, q.p (v i) = 1)
    (L : ℕ → E →L[ℂ] ℂ) (hL : ∀ i x, ‖L i x‖ ≤ q.p x) :
    ∃ M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ, ∀ φ,
      Tendsto (fun i ↦ L i ((Window.unit c).smear hs (r i) φ (v i))) along (𝓝 (M φ)) := by
  let a := Window.unit c
  let u (i) := windowCoefficient hs a (r i) (v i) (L i)
  obtain ⟨C, _, hC⟩ := a.cost_bound q
  have hb (φ : 𝓢(Box n, ℂ)) (i : ℕ) : ‖u i φ‖ ≤ C * ∫ x, ‖φ x‖ := by
    apply (hL i _).trans
    simpa only [hv i, mul_one] using a.smear_bound hs q hC (r i) φ (v i)
  choose m hm using fun φ ↦ bounded_limit _ (hb φ)
  exact ⟨limitFunctional hs (M := m) hm, hm⟩

theorem translated_limit (r : ℕ → ℝ) (hv : ∀ i, q.p (v i) = 1) :
    ∃ l : G → 𝓢(Box n, ℂ) → ℝ, ∀ g φ,
      Tendsto (fun i ↦ q.p (π g⁻¹ ((Window.unit c).smear hs (r i) φ (v i)))) along
        (𝓝 (l g φ)) := by
  obtain ⟨C, _, hC⟩ := (Window.unit c).cost_bound q
  have h (g : G) (φ : 𝓢(Box n, ℂ)) : ∃ a, Tendsto
      (fun i ↦ q.p (π g⁻¹ ((Window.unit c).smear hs (r i) φ (v i)))) along (𝓝 a) := by
    refine bounded_limit _ (C := q.cost g⁻¹ * (C * ∫ x, ‖φ x‖)) fun i ↦ ?_
    rw [Real.norm_of_nonneg (apply_nonneg _ _)]
    apply (q.bound _ _).trans
    apply mul_le_mul_of_nonneg_left _ (q.pos _).le
    simpa only [hv i, mul_one] using (Window.unit c).smear_bound hs q hC (r i) φ (v i)
  choose l hl using h
  exact ⟨l, hl⟩

end BMSZ.Howe.Scale
