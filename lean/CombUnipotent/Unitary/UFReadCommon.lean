import CombUnipotent.Unitary.UFReadAction
import CombUnipotent.Unitary.UFReadBoth
import CombUnipotent.Unitary.UFReadOutputs
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The real coefficient gives a common operator with finite orbits of its values. -/
theorem hilbertRead_common_operator [CompleteSpace V] (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (h : unitaryMatrixAction T) (a : I → ℂ) (v : I → ℂ) (b : K → ℝ) (hb : ∀ k, matrixTest a (T k⁻¹) v = (b k : ℂ))  : ∃ (c : ℝ) (L : V →L[ℝ] V), (∀ w, ∃ x : PiLp 2 (fun _ : I => V), hilbertRead v x = L w ∧ ∀ k, U k (L w) = hilbertRead (T k *ᵥ v) x ∧ U k (L w) ∈ Submodule.span ℂ (Set.range fun i : I => x i)) ∧ ∀ w, (c, L w) ∈ closure (convexHull ℝ (Set.range fun k => (b k, b k • U k w))) := by
  obtain ⟨S, hS⟩ := hilbertRead_action T (1 : K →* (ℂ ≃ₗᵢ[ℂ] ℂ)) h
  obtain ⟨R, hR⟩ := hilbertRead_action T U h
  obtain ⟨c, L, hy, hf, hh⟩ := hilbertRead_real_pair T U a v b hb S hS R hR
  exact ⟨c, L, hilbertRead_finite_outputs T U v R hR L hf, hh⟩

end BMSZ.Theory.Paper.JAMS
