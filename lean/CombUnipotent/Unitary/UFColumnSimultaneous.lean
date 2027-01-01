import CombUnipotent.Unitary.UFColumnPower
import CombUnipotent.Unitary.UFColumnPair
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A single finite unitary column realizes both translated power tests. -/
theorem unitaryPeak_simultaneous_translates [Fintype I] [DecidableEq I] [Nonempty I] (D : K →* (H ≃ₗᵢ[ℂ] H)) (b : OrthonormalBasis I ℂ H) (hc : ∀ i, Continuous (fun k : K => D k (b i))) (m : ℕ) {V₁ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] (r : K →* Module.End ℂ V₁) : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (T : K → Matrix J J ℂ) (τ : K →* Module.End ℂ (J → ℂ)) (a v : J → ℂ), unitaryMatrixAction T ∧ (∀ k, τ k = matrixColumnAction T k) ∧ ∀ (k : K) (w : V₁), columnConjugation (1 : K →* Module.End ℂ ℂ) τ k (matrixRow a) v = ((unitaryPeak D b k ^ m : ℝ) : ℂ) ∧ columnConjugation r τ k (columnTensor (matrixRow a) w) v = (unitaryPeak D b k ^ m) • r k w := by
  obtain ⟨J, instJ, instDec, T, τ, a, v, hT, hτ, hpow⟩ :=
    unitaryPeak_column_action D b hc m
  letI : Fintype J := instJ
  letI : DecidableEq J := instDec
  refine ⟨J, instJ, instDec, T, τ, a, v, hT, hτ, ?_⟩
  intro k w
  exact columnConjugation_pair r τ (matrixRow a) v
    (fun k => unitaryPeak D b k ^ m) hpow k w

end BMSZ.Theory.Paper.JAMS
