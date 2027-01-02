import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.Unitary.UFContractCoordinate
import CombUnipotent.Unitary.UFContractSymbols

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A single element of the full cover makes all transformed coordinates smaller than one half. -/
theorem frequency_contract_small (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) (ξ : ι → ℝ) (hz : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → Matrix.trace ((∑ i, (ξ i : ℂ) • LinearMap.toMatrix e e (dualAxis S.sig a i).val) ^ r) = 0) : ∃ g : S.G, ∀ j : ι, |(∑ i, a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i * ξ i)| < 1 / 2 := by
  obtain ⟨g, hg⟩ := contract_small a (ξ := ξ) (one_ne_zero : (1 : ℂ) ≠ 0)
    (frequency_contract_symbols S a e ξ hz) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨g, fun j ↦ ?_⟩
  rw [← frequency_contract_coordinate S a ξ g j, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans_lt hg

end BMSZ.Theory.Paper.JAMS
