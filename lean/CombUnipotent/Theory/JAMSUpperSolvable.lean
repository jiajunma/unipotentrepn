import CombUnipotent.Theory.JAMSColumnTrace

/-! # Solvability and the matrix trace criterion for every enlargement -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module
open BMSZ.Counting.Continuation.AV

theorem upper_solvable (f : Family) (n : ℕ) :
    LieAlgebra.IsSolvable (matrixUpper f n) := by
  classical
  let B := Pi.basisFun ℂ (Fin n)
  let a := Equiv.refl (Fin n)
  letI : LieAlgebra.IsSolvable (triangular B a) := triangular_solvable B a
  let r : matrixUpper f n →ₗ⁅ℂ⁆ triangular B a :=
    { toFun := fun x ↦ ⟨definingColumns f n x.val, (defining_triangular x.val).mpr x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (definingColumns f n) x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (definingColumns f n) c x.val)
      map_lie' := fun {x y} ↦ Subtype.ext (LieHom.map_lie (definingColumns f n) x.val y.val) }
  have hi : Function.Injective r := by
    intro x y h
    exact Subtype.ext (defining_injective f n (congrArg Subtype.val h))
  exact hi.lieAlgebra_isSolvable

theorem solvable_matrix_trace {f : Family} {n : ℕ} (C : LieSubalgebra ℂ (f.Lie n))
    [LieAlgebra.IsSolvable C] {x y z : f.Lie n} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    (x.val * (⁅y,z⁆ : f.Lie n).val).trace = 0 := by
  rw [← defining_trace_mul x ⁅y, z⁆]
  exact solvable_column_trace C ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩

end BMSZ.Theory.Paper.JAMS.Family
