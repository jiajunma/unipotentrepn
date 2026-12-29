import CombUnipotent.Symmetric.MarkedMatrixTopology
import CombUnipotent.Symmetric.MarkedCircleTorus
import Mathlib.Topology.Algebra.GroupWithZero

/-! # The ordinary diagonal torus as a topological matrix group -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Frame
open Module

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {B : Basis (Fin n) ℂ V}
  {x : Marked n} {u : Bool} {G : Subgroup (V ≃ₗ[ℂ] V)}
  (h : ∀ z, diag B z ∈ G ↔ z ∈ x.torus u)

theorem continuous_torus {T : Type*} [TopologicalSpace T] {f : T → x.torus u}
    (hf : ∀ i, Continuous fun t ↦ values (f t) i) : Continuous f := by
  have he : Continuous fun t ↦ (f t).val := continuous_pi fun i ↦
    Units.isEmbedding_val₀.continuous_iff.mpr (hf i)
  exact he.subtype_mk fun t ↦ (f t).property

theorem diagonal_coordinates (z : x.torus u) :
    coordinates B (diagonalEquiv h z).val.val = Matrix.diagonal (values z) :=
  diag_matrix B z.val

theorem diagonal_read (k : lineGroup B G.subtype) (i : Fin n) :
    values ((diagonalEquiv h).symm k) i = coordinates B k.val.val i i := by
  obtain ⟨z, rfl⟩ := (diagonalEquiv h).surjective k
  rw [MulEquiv.symm_apply_apply, diagonal_coordinates, Matrix.diagonal_apply_eq]

theorem continuous_diagonal :
    letI := matrixTopology B
    Continuous (diagonalEquiv h) := by
  let := matrixTopology B
  have hc : Continuous fun z : x.torus u ↦ coordinates B (diagonalEquiv h z).val.val := by
    simp_rw [diagonal_coordinates]
    exact (continuous_pi fun i ↦ x.valueChar_continuous u i).matrix_diagonal
  have hf : Continuous fun z : x.torus u ↦ (diagonalEquiv h z).val.val :=
    continuous_induced_rng.mpr hc
  exact (hf.subtype_mk fun z ↦ (diagonalEquiv h z).val.property).subtype_mk
    fun z ↦ (diagonalEquiv h z).property

theorem continuous_read :
    letI := matrixTopology B
    Continuous (diagonalEquiv h).symm := by
  let := matrixTopology B
  have hc : Continuous fun k : lineGroup B G.subtype ↦ coordinates B k.val.val :=
    (coordinates_continuous B).comp (continuous_subtypeVal.comp continuous_subtypeVal)
  apply continuous_torus
  intro i
  simp_rw [diagonal_read]
  exact hc.matrix_elem i i

def diagonal_homeomorph :
    letI := matrixTopology B
    x.torus u ≃ₜ lineGroup B G.subtype :=
  letI := matrixTopology B
  { (diagonalEquiv h).toEquiv with
    continuous_toFun := continuous_diagonal h
    continuous_invFun := continuous_read h }

end BMSZ.Counting.Symmetric.Marked.Frame
