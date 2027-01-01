import CombUnipotent.Unitary.UFIsomApply
import CombUnipotent.Unitary.UFIsomAdd
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Conjugation on the Hilbert sum is additive. -/
theorem hilbertColumnAction_add
    (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (k : K)
    (x y : PiLp 2 (fun _ : I => V)) :
    hilbertColumnAction T U k (x + y) =
      hilbertColumnAction T U k x + hilbertColumnAction T U k y := by
  apply PiLp.ext
  intro i
  change hilbertColumnAction T U k (x + y) i =
    hilbertColumnAction T U k x i + hilbertColumnAction T U k y i
  rw [hilbertColumnAction_apply, hilbertColumnAction_apply,
    hilbertColumnAction_apply]
  change U k (mixColumns (T k⁻¹) (fun j => x j + y j) i) =
    U k (mixColumns (T k⁻¹) (fun j => x j) i) +
      U k (mixColumns (T k⁻¹) (fun j => y j) i)
  rw [mixColumns_add, map_add]

end BMSZ.Theory.Paper.JAMS
