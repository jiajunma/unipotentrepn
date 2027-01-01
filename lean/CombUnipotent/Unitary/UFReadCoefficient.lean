import CombUnipotent.Unitary.UFReadCommon
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The joint assertion works for any inverse real test with a finite unitary realization. -/
theorem hilbertRead_finite_coefficient [CompleteSpace V] (U : K →* (V ≃ₗᵢ[ℂ] V)) (b : K → ℝ) (f : K → ℂ) (hf : finiteUnitaryCoefficient f) (hb : ∀ k, f k⁻¹ = (b k : ℂ)) : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (T : K → Matrix I I ℂ) (v : I → ℂ) (c : ℝ) (L : V →L[ℝ] V), unitaryMatrixAction T ∧ (∀ w, ∃ x : PiLp 2 (fun _ : I => V), hilbertRead v x = L w ∧ ∀ k, U k (L w) = hilbertRead (T k *ᵥ v) x ∧ U k (L w) ∈ Submodule.span ℂ (Set.range fun i : I => x i)) ∧ ∀ w, (c, L w) ∈ closure (convexHull ℝ (Set.range fun k => (b k, b k • U k w))) := by
  rcases hf with ⟨J, hJ, hD, T, a, v, hT, hval⟩
  letI : Fintype J := hJ
  letI : DecidableEq J := hD
  have hb' : ∀ k, matrixTest a (T k⁻¹) v = (b k : ℂ) := by
    intro k
    simpa only [hval k⁻¹] using hb k
  obtain ⟨c, L, hL, hcl⟩ :=
    hilbertRead_common_operator T U hT a v b hb'
  exact ⟨J, hJ, hD, T, v, c, L, hT, hL, hcl⟩

end BMSZ.Theory.Paper.JAMS
