import CombUnipotent.Unitary.UFReadTranslate
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The real coefficient acts on each translated input vector. -/
theorem hilbertRead_vector_value (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (a : I → ℂ) (v : I → ℂ) (b : K → ℝ) (hb : ∀ k, matrixTest a (T k⁻¹) v = (b k : ℂ)) (R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hR : ∀ k x, R k x = hilbertColumnAction T U k x) (A : PiLp 2 (fun _ : I => V) →L[ℝ] V) (hA : ∀ x, A x = hilbertRead v x) (D : V →L[ℝ] PiLp 2 (fun _ : I => V)) (hD : ∀ w, D w = hilbertInput a w) (k : K) (w : V) : A (R k (D w)) = b k • U k w := by
  rw [hA, hD, hilbertRead_translated_input T U R hR a v k w, hb k, Complex.coe_smul]

end BMSZ.Theory.Paper.JAMS
