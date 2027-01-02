import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import CombUnipotent.Unitary.UFIndexNorm
import CombUnipotent.Unitary.UFIndexInverse

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- One tail gives both a unit vector and a uniform bound on the inverse normalizing factor. -/
theorem frequency_output_tail (x : ℕ → W) (v : ℕ → W) (s : ℝ) (hs : 0 < s) (hv : ∀ n, ‖v n‖ = 1) (hx : Tendsto (fun n => x n - s • v n) atTop (𝓝 0)) (hu : ∀ᶠ n in atTop, ‖(‖x n‖⁻¹ • x n)‖ = 1) : ∃ N : ℕ, ∀ n, ‖(‖x (n+N)‖⁻¹ • x (n+N))‖ = 1 ∧ ‖x (n+N)‖⁻¹ ≤ s⁻¹ + 1 := by
  letI : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
  have hn : Tendsto (fun n => ‖x n‖) atTop (𝓝 s) := rayleigh_sequence_norm x v s hs hv hx
  have hinv := rayleigh_sequence_inverse x s hs hn
  have h_ev : ∀ᶠ n in atTop, ‖x n‖⁻¹ < s⁻¹ + 1 := hinv.eventually_lt_const (lt_add_one s⁻¹)
  have hcomb : ∀ᶠ n in atTop, ‖(‖x n‖⁻¹ • x n)‖ = 1 ∧ ‖x n‖⁻¹ < s⁻¹ + 1 :=
    Filter.Eventually.and hu h_ev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hcomb
  refine ⟨N, fun n => ?_⟩
  obtain ⟨h1, h2⟩ := hN (n + N) (Nat.le_add_left N n)
  exact ⟨h1, le_of_lt h2⟩

end BMSZ.Theory.Paper.JAMS
