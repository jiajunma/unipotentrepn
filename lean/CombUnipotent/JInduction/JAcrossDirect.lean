import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- A simple coordinate of a Verma vector forces the label coset. -/
theorem verma_integral_direct_label (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (y k : R.weyl) (h : (Z.irreducible P c lam).coord k ((Z.basis P c lam).b y) ≠ 0) : y⁻¹ * k ∈ (R.integralGroup lam) := by
  rw [Z.direct P c lam y k] at h
  apply Z.direct_support lam (Q.regular lam R.root_geometry).choose y k
  intro hzero
  exact h (by simp [hzero])

end BMSZ.Counting.Continuation.AV.Standards
