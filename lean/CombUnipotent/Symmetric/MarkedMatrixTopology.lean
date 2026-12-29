import CombUnipotent.Symmetric.MarkedDiagonalGroup
import Mathlib.Topology.Instances.Matrix

/-! # The ordinary matrix topology of a complex vector space is independent of basis -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Frame
open Module TopologicalSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (B : Basis ι ℂ V) (C : Basis κ ℂ V)

def coordinates (g : V ≃ₗ[ℂ] V) : Matrix ι ι ℂ :=
  LinearMap.toMatrix B B g.toLinearMap

theorem coordinates_injective : Function.Injective (coordinates B) := by
  intro g h he
  exact LinearEquiv.toLinearMap_injective ((LinearMap.toMatrix B B).injective he)

theorem coordinates_change (g : V ≃ₗ[ℂ] V) :
    coordinates C g = LinearMap.toMatrix B C LinearMap.id * coordinates B g *
      LinearMap.toMatrix C B LinearMap.id := by
  unfold coordinates
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  rfl

theorem continuous_change {T : Type*} [TopologicalSpace T] {f : T → V ≃ₗ[ℂ] V}
    (h : Continuous fun t ↦ coordinates B (f t)) : Continuous fun t ↦ coordinates C (f t) := by
  simp_rw [coordinates_change B C]
  exact (continuous_const.matrix_mul h).matrix_mul continuous_const

def matrixTopology : TopologicalSpace (V ≃ₗ[ℂ] V) :=
  induced (coordinates B) inferInstance

theorem coordinates_continuous :
    letI := matrixTopology B
    Continuous (coordinates B) :=
  continuous_induced_dom

theorem matrixTopology_le : matrixTopology B ≤ matrixTopology C := by
  let := matrixTopology B
  exact continuous_iff_le_induced.mp
    (continuous_change B C (f := id) (coordinates_continuous B))

theorem matrixTopology_eq : matrixTopology B = matrixTopology C :=
  le_antisymm (matrixTopology_le B C) (matrixTopology_le C B)

end BMSZ.Counting.Symmetric.Marked.Frame
