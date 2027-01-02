import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JAcrossProduct
import CombUnipotent.JInduction.JAcrossCoordinates

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- A right edge between simple coherent families stays in one integral coset. -/
theorem verma_integral_right_edge (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (j k : R.weyl) (he : edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k) : j⁻¹ * k ∈ (R.integralGroup lam) := by
  have := R.root_geometry.finite
  letI := Fintype.ofFinite ↥R.weyl
  obtain ⟨h, hh⟩ := he
  have hh' : (Z.irreducible P c lam).coord k ((rightAction P c lam) h ((Z.irreducible P c lam) j)) ≠ 0 := by
    simpa only [Basis.coord_apply] using hh
  rw [verma_integral_right_coordinates Z P c lam j k h] at hh'
  have hex : ∃ x : R.weyl, (Z.jantzen P c lam j x : ℂ) • (Z.irreducible P c lam).coord k ((Z.basis P c lam).b (x * h.val⁻¹)) ≠ 0 := by
    by_contra hzero
    apply hh'
    apply Finset.sum_eq_zero
    intro x _
    by_contra hterm
    exact hzero ⟨x, hterm⟩
  obtain ⟨x, hx⟩ := hex
  exact verma_integral_coordinate_product Z P c lam j k h x hx

end BMSZ.Counting.Continuation.AV.Standards
