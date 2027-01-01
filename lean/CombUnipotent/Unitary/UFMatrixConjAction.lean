import CombUnipotent.Unitary.UFMatrixConjOne
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Entrywise conjugation gives another unitary action. -/
theorem matrix_action_conj [Fintype I] [DecidableEq I] (T : K → Matrix I I ℂ) (hT : unitaryMatrixAction T) : unitaryMatrixAction (fun k => (T k).map (conj : ℂ →+* ℂ)) := by
  rcases hT with ⟨h1, hmul, hinv, hcont⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (T 1).map (conj : ℂ →+* ℂ) = 1
    rw [h1]
    exact matrix_conj_one
  · intro g h
    change (T (g * h)).map (conj : ℂ →+* ℂ) =
      (T g).map (conj : ℂ →+* ℂ) * (T h).map (conj : ℂ →+* ℂ)
    rw [hmul g h, Matrix.map_mul (f := (conj : ℂ →+* ℂ))]
  · intro k
    change (T k⁻¹).map (conj : ℂ →+* ℂ) = ((T k).map (conj : ℂ →+* ℂ))ᴴ
    rw [hinv k]
    exact Matrix.conjTranspose_map (conj : ℂ →+* ℂ) (fun z => rfl)
  · intro i j
    change Continuous (fun k => conj (T k i j))
    exact Complex.continuous_conj.comp (hcont i j)

end BMSZ.Theory.Paper.JAMS
