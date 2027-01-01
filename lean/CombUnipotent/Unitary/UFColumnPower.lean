import CombUnipotent.Unitary.UFColumnHom
import CombUnipotent.Unitary.UFColumnValue
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inverse peak test uses a single column action with its unitary matrix witness. -/
theorem unitaryPeak_column_action [Fintype I] [DecidableEq I] [Nonempty I] (D : K →* (H ≃ₗᵢ[ℂ] H)) (b : OrthonormalBasis I ℂ H) (hc : ∀ i, Continuous (fun k : K => D k (b i))) (m : ℕ) : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (T : K → Matrix J J ℂ) (τ : K →* Module.End ℂ (J → ℂ)) (a v : J → ℂ), unitaryMatrixAction T ∧ (∀ k, τ k = matrixColumnAction T k) ∧ ∀ k : K, matrixRow a (τ k⁻¹ v) = ((unitaryPeak D b k ^ m : ℝ) : ℂ) := by
  obtain ⟨J, hJ, hJd, T, a, v, hT, hval⟩ :=
    unitaryPeak_inverse_test D b hc m
  letI : Fintype J := hJ
  letI : DecidableEq J := hJd
  obtain ⟨τ, hτ⟩ := matrixColumnAction_hom T hT
  refine ⟨J, hJ, hJd, T, τ, a, v, hT, hτ, ?_⟩
  intro k
  exact matrixColumnAction_value T τ hτ a v
    (fun k : K => ((unitaryPeak D b k ^ m : ℝ) : ℂ)) hval k

end BMSZ.Theory.Paper.JAMS
