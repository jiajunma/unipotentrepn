import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.Unitary.UFContractTrace

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The finite weighted traces give all the required ordered symbols. -/
theorem frequency_contract_symbols (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) (ξ : ι → ℝ) (hz : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → Matrix.trace ((∑ i, (ξ i : ℂ) • LinearMap.toMatrix e e (dualAxis S.sig a i).val) ^ r) = 0) : ∀ r : ℕ, 0 < r → r ≤ Module.finrank ℂ S.V → symbol S.sig a ξ 1 r = 0 := by
  intro r hr hd
  rw [Module.finrank_eq_card_basis e] at hd
  rw [symbol_eq S.sig a ξ 1 r, one_pow, one_mul, ← frequency_contract_trace S a e ξ r]
  apply hz r hr hd

end BMSZ.Theory.Paper.JAMS
