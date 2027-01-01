import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The conjugation action has the prescribed components. -/
theorem hilbertColumnAction_apply
    (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (k : K)
    (x : PiLp 2 (fun _ : I => V)) (i : I) :
    hilbertColumnAction T U k x i =
      U k (mixColumns (T k⁻¹) (fun j => x j) i) := by
  rfl

end BMSZ.Theory.Paper.JAMS
