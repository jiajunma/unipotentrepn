import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology RealInnerProductSpace
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Distinct grades give an injective real tangent map. -/
theorem levi_basis_tangent (l : κ → ℤ) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) : Function.Injective (radicalTangent X Z) := by
  rintro ⟨x, z⟩ ⟨y, w⟩ h
  change x.val + z.val = y.val + w.val at h
  have hxy : x = y := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    by_cases hij : l i - l j = 1
    · have hz0 : z.val i j = 0 := hz z i j (by rw [hij]; decide)
      have hw0 : w.val i j = 0 := hz w i j (by rw [hij]; decide)
      have h' := congrArg (fun A : Matrix κ κ ℂ => A i j) h
      simpa only [Matrix.add_apply, hz0, hw0, add_zero] using h'
    · have hx0 : x.val i j = 0 := hx x i j hij
      have hy0 : y.val i j = 0 := hx y i j hij
      simp only [hx0, hy0]
  subst y
  have hzw : z = w := Subtype.ext (add_left_cancel h)
  subst w
  rfl

end BMSZ.Theory.LeviExtension
