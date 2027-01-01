import CombUnipotent.Unitary.UFReadTranslate
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The simultaneous trivial representation has the same real coefficient. -/
theorem hilbertRead_scalar_value (T : K → Matrix I I ℂ) (a : I → ℂ) (v : I → ℂ) (b : K → ℝ) (hb : ∀ k, matrixTest a (T k⁻¹) v = (b k : ℂ)) (S : K →* (PiLp 2 (fun _ : I => ℂ) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))) (hS : ∀ k x, S k x = hilbertColumnAction T (1 : K →* (ℂ ≃ₗᵢ[ℂ] ℂ)) k x) (B : PiLp 2 (fun _ : I => ℂ) →L[ℝ] ℝ) (hB : ∀ x, B x = (hilbertRead v x).re) (k : K) : B (S k (hilbertInput a (1 : ℂ))) = b k := by
  rw [hB]
  rw [hilbertRead_translated_input T (1 : K →* (ℂ ≃ₗᵢ[ℂ] ℂ)) S hS a v k (1 : ℂ), hb]
  simp [smul_eq_mul]

end BMSZ.Theory.Paper.JAMS
