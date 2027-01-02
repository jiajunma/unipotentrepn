import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JAcrossStep
import CombUnipotent.JInduction.JAcrossPath
import CombUnipotent.JInduction.JCellSelf
import CombUnipotent.JInduction.JCellReach
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Every translated column is the same subrepresentation of the restricted symmetric power. -/
theorem verma_integral_cell_equal (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (d : ℕ) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ d)) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) : ∀ j ∈ (Z.doubleCell P c lam u), (rankColumn ((R.symmetric d).comp (R.integralGroup lam).subtype) ((R.symmetric d) u⁻¹ (v u))) = (rankColumn ((R.symmetric d).comp (R.integralGroup lam).subtype) ((R.symmetric d) j⁻¹ (v j))) := by
  have hu : u ∈ Z.doubleCell P c lam u := verma_cell_self Z P c lam u
  intro j hj
  exact integral_path_equal (I := ↥(Z.doubleCell P c lam u))
    (fun i l : ↥(Z.doubleCell P c lam u) =>
      edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action
          (Z.irreducible P c lam) i.val l.val ∨
        edge (V := Coh (P.system c.χ lam)) (rightAction P c lam)
          (Z.irreducible P c lam) i.val l.val)
    (fun i => rankColumn ((R.symmetric d).comp (R.integralGroup lam).subtype)
      ((R.symmetric d) (i.val)⁻¹ (v i.val)))
    (fun i l he =>
      verma_integral_cell_step Z P c lam u d v f hv hf hc hl hr i.val l.val
        i.property l.property he)
    ⟨u, hu⟩ ⟨j, hj⟩
    (verma_cell_reach Z P c lam u hu ⟨j, hj⟩)

end BMSZ.Counting.Continuation.AV.Standards
