import CombUnipotent.Unitary.UFJointLinear
import CombUnipotent.Unitary.UFReadHull
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Projection gives one scalar and one continuous operator with fixed column witnesses. -/
theorem hilbertRead_projection [CompleteSpace V] (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (a : I → ℂ) (v : I → ℂ) (b : K → ℝ) (hb : ∀ k, matrixTest a (T k⁻¹) v = (b k : ℂ)) (S : K →* (PiLp 2 (fun _ : I => ℂ) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))) (hS : ∀ k x, S k x = hilbertColumnAction T (1 : K →* (ℂ ≃ₗᵢ[ℂ] ℂ)) k x) (R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hR : ∀ k x, R k x = hilbertColumnAction T U k x) (B : PiLp 2 (fun _ : I => ℂ) →L[ℝ] ℝ) (hB : ∀ x, B x = (hilbertRead v x).re) (A : PiLp 2 (fun _ : I => V) →L[ℝ] V) (hA : ∀ x, A x = hilbertRead v x) (D : V →L[ℝ] PiLp 2 (fun _ : I => V)) (hD : ∀ w, D w = hilbertInput a w)  : ∃ (c : ℝ) (L : V →L[ℝ] V), (∃ y, (∀ k, S k y = y) ∧ (hilbertRead v y).re = c) ∧ (∀ w, ∃ x, (∀ k, R k x = x) ∧ hilbertRead v x = L w) ∧ ∀ w, (c, L w) ∈ closure (convexHull ℝ (Set.range fun k => (b k, b k • U k w))) := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  obtain ⟨c, L, hs, hr, hsim⟩ :=
    paired_orbit_linear_input S R B A D (hilbertInput a (1 : ℂ))
  refine ⟨c, L, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, hBy⟩ := hs
    refine ⟨y, (realFixedSpace_mem S y).mp hy, ?_⟩
    exact (hB y).symm.trans hBy
  · intro w
    obtain ⟨x, hx, hAx⟩ := hr w
    refine ⟨x, (realFixedSpace_mem R x).mp hx, ?_⟩
    exact (hA x).symm.trans hAx
  · exact hilbertRead_joint_hull T U a v b hb S hS R hR B hB A hA D hD c L hsim

end BMSZ.Theory.Paper.JAMS
