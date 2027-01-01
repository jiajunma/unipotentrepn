import CombUnipotent.Unitary.UFIsomApply
import CombUnipotent.Unitary.UFIsomEvalMap
import CombUnipotent.Unitary.UFIsomEvalMix
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The Hilbert representation realizes the required operator translate. -/
theorem hilbertColumnAction_evaluate (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (k : K) (v : I → ℂ) (x : PiLp 2 (fun _ : I => V)) : columnEvaluate v (fun i => hilbertColumnAction T U k x i) = U k (columnEvaluate (T k⁻¹ *ᵥ v) (fun j => x j)) := by
  simp only [hilbertColumnAction_apply]
  rw [columnEvaluate_map (U k) v (mixColumns (T k⁻¹) (fun j => x j))]
  rw [columnEvaluate_mix (T k⁻¹) v (fun j => x j)]

end BMSZ.Theory.Paper.JAMS
