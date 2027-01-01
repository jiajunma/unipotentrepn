import CombUnipotent.Unitary.UFReadRe
import CombUnipotent.Unitary.UFReadReal
import CombUnipotent.Unitary.UFReadInputReal
import CombUnipotent.Unitary.UFReadProject
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The two concrete column actions yield the projected pair. -/
theorem hilbertRead_real_pair [CompleteSpace V] (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (a : I → ℂ) (v : I → ℂ) (b : K → ℝ) (hb : ∀ k, matrixTest a (T k⁻¹) v = (b k : ℂ)) (S : K →* (PiLp 2 (fun _ : I => ℂ) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))) (hS : ∀ k x, S k x = hilbertColumnAction T (1 : K →* (ℂ ≃ₗᵢ[ℂ] ℂ)) k x) (R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hR : ∀ k x, R k x = hilbertColumnAction T U k x)  : ∃ (c : ℝ) (L : V →L[ℝ] V), (∃ y, (∀ k, S k y = y) ∧ (hilbertRead v y).re = c) ∧ (∀ w, ∃ x, (∀ k, R k x = x) ∧ hilbertRead v x = L w) ∧ ∀ w, (c, L w) ∈ closure (convexHull ℝ (Set.range fun k => (b k, b k • U k w))) := by
  obtain ⟨B, hB⟩ := hilbertRead_re v
  obtain ⟨A, hA⟩ := hilbertRead_real (V := V) v
  obtain ⟨D, hD⟩ := hilbertInput_real (V := V) a
  exact hilbertRead_projection T U a v b hb S hS R hR B hB A hA D hD

end BMSZ.Theory.Paper.JAMS
