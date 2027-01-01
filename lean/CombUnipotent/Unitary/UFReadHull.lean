import CombUnipotent.Unitary.UFReadScalar
import CombUnipotent.Unitary.UFReadVector
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The evaluated pair has the same hull as the weighted real orbit. -/
theorem hilbertRead_joint_hull (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (a : I → ℂ) (v : I → ℂ) (b : K → ℝ) (hb : ∀ k, matrixTest a (T k⁻¹) v = (b k : ℂ)) (S : K →* (PiLp 2 (fun _ : I => ℂ) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))) (hS : ∀ k x, S k x = hilbertColumnAction T (1 : K →* (ℂ ≃ₗᵢ[ℂ] ℂ)) k x) (R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hR : ∀ k x, R k x = hilbertColumnAction T U k x) (B : PiLp 2 (fun _ : I => ℂ) →L[ℝ] ℝ) (hB : ∀ x, B x = (hilbertRead v x).re) (A : PiLp 2 (fun _ : I => V) →L[ℝ] V) (hA : ∀ x, A x = hilbertRead v x) (D : V →L[ℝ] PiLp 2 (fun _ : I => V)) (hD : ∀ w, D w = hilbertInput a w) (c : ℝ) (L : V →L[ℝ] V) (hs : ∀ w, (c, L w) ∈ closure (convexHull ℝ (Set.range fun k => (B (S k (hilbertInput a (1 : ℂ))), A (R k (D w)))))) : ∀ w, (c, L w) ∈ closure (convexHull ℝ (Set.range fun k => (b k, b k • U k w))) := by
  intro w
  have hfun :
      (fun k => (B (S k (hilbertInput a (1 : ℂ))), A (R k (D w)))) =
        (fun k => (b k, b k • U k w)) := by
    funext k
    rw [hilbertRead_scalar_value T a v b hb S hS B hB k,
      hilbertRead_vector_value T U a v b hb R hR A hA D hD k w]
  have h := hs w
  rw [hfun] at h
  exact h

end BMSZ.Theory.Paper.JAMS
