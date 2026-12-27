import CombUnipotent.Analysis.OpenCellFrechetContinuous
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Weak vector integration in Fréchet spaces

The explicit Fréchet hypotheses are converted here to the seminorm
form of the integral theorem. Continuous linear maps commute with it.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Frechet
open MeasureTheory
open scoped ComplexOrder

variable {G E F : Type*} [MeasurableSpace G] {μ : Measure G}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] {u : G → E} {y : E}

theorem Represents.map (h : Represents μ u y) (T : E →L[ℂ] F) :
    Represents μ (T ∘ u) (T y) := fun L ↦ h (L.comp T)

theorem SummableIn.map (h : SummableIn μ u) (T : E →L[ℂ] F) :
    SummableIn μ (T ∘ u) :=
  ⟨T.continuous.comp_stronglyMeasurable h.measurable,
    fun p hp ↦ h.bound (p.comp T.toLinearMap) (hp.comp T.continuous)⟩

variable [SigmaFinite μ] [IsUniformAddGroup E] [CompleteSpace E]

theorem SummableIn.map_integral [PolynormableSpace ℂ E]
    [IsUniformAddGroup F] [CompleteSpace F] [T2Space F] [PolynormableSpace ℂ F]
    (h : SummableIn μ u) (T : E →L[ℂ] F) :
    T h.integral = (h.map T).integral :=
  (h.represents.map T).unique (h.map T).represents

variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E] [ContinuousSMul ℂ E]
  [T2Space E] [LocallyConvexSpace ℂ E] [TopologicalSpace.PseudoMetrizableSpace E]
  [TopologicalSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]

/-- The integral exists uniquely for continuous functions of integrable
growth in every seminorm on a Fréchet space. -/
theorem exists_unique (hc : Continuous u)
    (h : ∀ p : Seminorm ℂ E, Continuous p →
      ∃ a : G → ℝ, Integrable a μ ∧ ∀ g, p (u g) ≤ a g) :
    ∃! y, Represents μ u y ∧ ∀ p : Seminorm ℂ E, Continuous p →
      p y ≤ ∫ g, p (u g) ∂μ := by
  have h' : SummableIn μ u := SummableIn.of_bound hc.stronglyMeasurable h
  exact ⟨h'.integral,⟨h'.represents,fun _ ↦ h'.integral_le⟩,fun _ hy ↦ hy.1.unique h'.represents⟩

theorem exists_unique_compact [IsFiniteMeasureOnCompacts μ]
    (hc : Continuous u) (hs : HasCompactSupport u) :
    ∃! y, Represents μ u y ∧ ∀ p : Seminorm ℂ E, Continuous p →
      p y ≤ ∫ g, p (u g) ∂μ :=
  exists_unique hc fun p hp ↦
    ⟨_,(SummableIn.of_compact hc hs).bound p hp,fun _ ↦ le_rfl⟩

end BMSZ.Analysis.OpenCell.Frechet
