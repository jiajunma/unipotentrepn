import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Group.Constructions
import CombUnipotent.Unitary.UFDomainBound
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The original domain inequality gives the upper bound test simultaneously on all translates. -/
theorem frequency_domain_test (S : ClassicalGroup) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (T : S.G →* (W ≃ₗᵢ[ℂ] W)) (J : W →ₗᵢ[ℂ] V) (hj : ∀ g x, J (T g x) = U g (J x)) (D : ι → W →ₗ[ℂ] W) (C : ℕ → ℝ) (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (u : ℕ → W) (hu : ∀ n, ‖u n‖ = 1) (htest : ∀ n x, ‖x‖ ≤ C n * compactTestNorm U P H α (J x) + h n * ‖fun i => D i x‖) : ∀ n g (r : ℝ), 0 ≤ r → (∀ i, ‖J ((h n : ℂ) • D i (T g (u n)))‖ ≤ r) → 1 ≤ C n * compactTestNorm U P H α (U g (J (u n))) + r := by
  intro n g r hr hder
  have z := htest n (T g (u n))
  rw [(T g).norm_map, hu n, hj g (u n)] at z
  exact z.trans (add_le_add le_rfl
    (frequency_domain_bound J D (T g (u n)) (h n) (hh n) r hr hder))

end BMSZ.Theory.Paper.JAMS
