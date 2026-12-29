import CombUnipotent.Symmetric.MarkedDiagonalTopology
import CombUnipotent.Symmetric.MarkedCoverSubgroup
import CombUnipotent.CountingProof.UnitaryTopology

/-! # Comparing line coordinates with the original topology of the signature sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Sheet
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {g : GroupLabel} (B : Basis (Fin n) ℂ (V g))

theorem projection_coordinates (k : group g) :
    Frame.coordinates (Pi.basisFun ℂ (Axis g)) (linear g k) = projection g k :=
  Matrix.toMatrix'_mulVecLin (projection g k)

theorem matrix_continuous : Continuous fun k : Lines B ↦ Frame.coordinates B (linear g k.val) := by
  apply continuous_change (Pi.basisFun ℂ (Axis g)) B
  simp_rw [projection_coordinates]
  exact (projection_cont g).comp continuous_subtypeVal

theorem forget_continuous :
    letI := matrixTopology B
    Continuous (forget B) := by
  let := matrixTopology B
  have hc : Continuous fun k : Lines B ↦ (forget B k).val.val :=
    continuous_induced_rng.mpr (matrix_continuous B)
  exact (hc.subtype_mk fun k ↦ (forget B k).val.property).subtype_mk
    fun k ↦ (forget B k).property

theorem into_lines {E : Type*} [Group E] [TopologicalSpace E] [ContinuousInv E]
    (f : E →* Lines B) (hm : Continuous fun x ↦ Frame.coordinates B (linear g (f x).val))
    (hs : Continuous fun x ↦ scalar g (f x).val) : Continuous f := by
  have hc := continuous_change B (Pi.basisFun ℂ (Axis g))
    (f := fun x ↦ linear g (f x).val) hm
  simp_rw [projection_coordinates] at hc
  have hf := into_group ((Lines B).subtype.comp f) hc hs
  exact hf.subtype_mk fun x ↦ (f x).property

theorem into_lines_of_base {E : Type*} [Group E] [TopologicalSpace E] [ContinuousInv E]
    (f : E →* Lines B)
    (hm : letI := matrixTopology B
          Continuous fun x ↦ forget B (f x))
    (hs : Continuous fun x ↦ scalar g (f x).val) : Continuous f := by
  let := matrixTopology B
  apply into_lines B f _ hs
  exact (coordinates_continuous B).comp (continuous_subtypeVal.comp (continuous_subtypeVal.comp hm))

end BMSZ.Counting.Symmetric.Marked.Sheet
