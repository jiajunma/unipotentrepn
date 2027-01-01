import CombUnipotent.Unitary.UFIsomApply
import CombUnipotent.Unitary.UFIsomSmul
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Conjugation on the Hilbert sum is complex linear. -/
theorem hilbertColumnAction_smul (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (k : K) (c : ℂ) (x : PiLp 2 (fun _ : I => V)) :
    hilbertColumnAction T U k (c • x) = c • hilbertColumnAction T U k x := by
  apply PiLp.ext
  intro i
  change hilbertColumnAction T U k (c • x) i = c • hilbertColumnAction T U k x i
  rw [hilbertColumnAction_apply, hilbertColumnAction_apply]
  change U k (mixColumns (T k⁻¹) (fun j => c • x j) i) =
    c • U k (mixColumns (T k⁻¹) (fun j => x j) i)
  rw [mixColumns_smul, map_smul]

end BMSZ.Theory.Paper.JAMS
