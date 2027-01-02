import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JAcrossChain
import CombUnipotent.JInduction.JAcrossDirect

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- A surviving inverse coefficient times a direct coordinate determines the original coset. -/
theorem verma_integral_coordinate_product (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (j k : R.weyl) (h : R.integralGroup lam) (x : R.weyl) (ht : (Z.jantzen P c lam j x : ℂ) • (Z.irreducible P c lam).coord k ((Z.basis P c lam).b (x * h.val⁻¹)) ≠ 0) : j⁻¹ * k ∈ (R.integralGroup lam) := by
  apply integral_label_chain (R.integralGroup lam) j x k h
  · by_contra hj
    have hz := Z.lemma_3_5 P c lam j x hj
    exact ht (by simp [hz])
  · apply verma_integral_direct_label Z P c lam (x * h.val⁻¹) k
    intro hk
    exact ht (by simp [hk])

end BMSZ.Counting.Continuation.AV.Standards
