import CombUnipotent.Theory.DistributionCharacter
import CombUnipotent.Analysis.OpenCellInductionPicture
import CombUnipotent.Analysis.OpenCellCompactOrbits

/-! # Single-group character normalization by nuclear traces -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis.OpenCell Analysis.OpenCell.Frechet Analysis.OpenCell.Induction
open MeasureTheory Filter Topology
open scoped Classical

/-- The vector family is bounded and the dual family is pointwise
bounded, hence equicontinuous on a Fréchet space. -/
structure Nuclear {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (a : ℕ → ℂ) (v : ℕ → X) (d : ℕ → X →L[ℂ] ℂ) : Prop where
  weights : Summable (fun i ↦ ‖a i‖)
  vectors : ∀ p : Seminorm ℂ X, Continuous p → ∃ C : ℝ, ∀ i, p (v i) ≤ C
  dual : ∀ x, ∃ C : ℝ, ∀ i, ‖d i x‖ ≤ C

/-- Ordinary one-group normalization of the trace of a smoothing
operator. The convolution identity may be checked on a separating
family of continuous probes. No parabolic occurs in this statement. -/
def TraceRule {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G)
    (D : CharacterSpace G) (π : Action G) : Prop :=
  ∀ (f : D.test) (a : ℕ → ℂ) (v : ℕ → π.V) (d : ℕ → π.V →L[ℂ] ℂ),
    Nuclear a v d → ∀ (S : Set (π.V →L[ℂ] ℂ)),
      (∀ x, (∀ L ∈ S, L x = 0) → x = 0) →
      (∀ x, ∀ L ∈ S, HasSum (fun i ↦ a i * d i x * L (v i))
        (∫ g, f.val g * L (π.act g x) ∂μ)) →
      D.trace π f = ∑' i, a i * d i (v i)

/-- Separated expansion before taking any trace. The compact
coefficient can always be normalized by its uniform norm. -/
structure KernelSeries (K E Y : Type) [TopologicalSpace K]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] where
  a : ℕ → ℂ
  v : ℕ → Y
  d : ℕ → E →L[ℂ] ℂ
  b : ℕ → K → ℂ
  weights : Summable (fun i ↦ ‖a i‖)
  vectors : ∀ p : Seminorm ℂ Y, Continuous p → ∃ C : ℝ, ∀ i, p (v i) ≤ C
  dual : ∃ p : Seminorm ℂ E, Continuous p ∧ ∀ i x, ‖d i x‖ ≤ p x
  profile : ∀ i, Continuous (b i)
  unit : ∀ i k, ‖b i k‖ ≤ 1

end BMSZ.Theory.WavefrontRow.Incidence.Germs
