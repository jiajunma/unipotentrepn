import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.Unitary.UFContractSymbols

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The same traced covector raises to a nilpotent defining endomorphism. -/
theorem frequency_contract_nilpotent (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) (ξ : ι → ℝ) (hz : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → Matrix.trace ((∑ i, (ξ i : ℂ) • LinearMap.toMatrix e e (dualAxis S.sig a i).val) ^ r) = 0) : IsNilpotent (raised S.sig a ξ).val := by
  exact (common_zeros S.sig a ξ (one_ne_zero : (1 : ℂ) ≠ 0)).mp (frequency_contract_symbols S a e ξ hz)

end BMSZ.Theory.Paper.JAMS
