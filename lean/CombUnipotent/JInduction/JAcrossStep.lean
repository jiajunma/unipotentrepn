import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JAcrossAt
import CombUnipotent.JInduction.JAcrossEdge
import CombUnipotent.JInduction.JAcrossTwist
import CombUnipotent.JInduction.JAcrossOrbit
import CombUnipotent.JInduction.JPathRow
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- An internal left or right edge preserves the concrete integral column. -/
theorem verma_integral_cell_step (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (d : ℕ) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ d)) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) (j k : R.weyl) (hj : j ∈ (Z.doubleCell P c lam u)) (hk : k ∈ (Z.doubleCell P c lam u)) (he : edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k ∨ edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k) : (rankColumn ((R.symmetric d).comp (R.integralGroup lam).subtype) ((R.symmetric d) j⁻¹ (v j))) = (rankColumn ((R.symmetric d).comp (R.integralGroup lam).subtype) ((R.symmetric d) k⁻¹ (v k))) := by
  have := R.root_geometry.finite
  obtain ⟨hj0, a, ha⟩ := verma_integral_rank_label Z P c lam j d (v j) (f j)
    (hv j hj) (hc j hj)
  obtain ⟨hk0, b, hb⟩ := verma_integral_rank_label Z P c lam k d (v k) (f k)
    (hv k hk) (hc k hk)
  rcases he with he | he
  · exact rank_row_line ((R.symmetric d).comp (R.integralGroup lam).subtype)
      ((R.symmetric d) j⁻¹ (v j)) (f j) hj0 (hf j hj) a ha
      ((R.symmetric d) k⁻¹ (v k)) (f k) hk0 (hf k hk) b hb
      (hl j hj k hk he)
  · obtain ⟨g, t, ht⟩ := integral_label_twist (R.integralGroup lam) (R.symmetric d) j k
      (v j) (v k) (verma_integral_right_edge Z P c lam j k he) (hr j hj k hk he)
    exact integral_orbit_column ((R.symmetric d).comp (R.integralGroup lam).subtype)
      ((R.symmetric d) j⁻¹ (v j)) (f j) hj0 (hf j hj) a ha
      ((R.symmetric d) k⁻¹ (v k)) hk0 ⟨g, t, ht⟩

end BMSZ.Counting.Continuation.AV.Standards
