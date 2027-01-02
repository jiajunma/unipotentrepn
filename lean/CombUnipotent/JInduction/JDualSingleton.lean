import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.JActionRight
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- An actual right intertwiner reads the inverse on a singleton. -/
theorem verma_right_dual_singleton (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (hG : R.integralGroup lam = ⊤) (e : Coh (P.system c.χ lam) ≃ₗ[ℂ] MonoidAlgebra ℂ R.weyl) (he : ∀ z, e z = vermaElement Z P c lam z) (U : Representation ℂ R.weyl X) (q : (rightAction P c lam).IntertwiningMap (U.comp (R.integralGroup lam).subtype)) (g : R.weyl) : q (e.symm (MonoidAlgebra.single g 1)) = U g⁻¹ (q (e.symm 1)) := by
  have := R.root_geometry.finite
  have hg : g⁻¹ ∈ R.integralGroup lam := by
    rw [hG]
    exact Subgroup.mem_top (g⁻¹)
  let t : R.integralGroup lam := ⟨g⁻¹, hg⟩
  have hinv : t.val⁻¹ = g := by
    change (g⁻¹)⁻¹ = g
    exact inv_inv g
  have heq : e.symm (MonoidAlgebra.single g 1) =
      rightAction P c lam t (e.symm 1) := by
    apply e.injective
    rw [e.apply_symm_apply, he, verma_element_right Z P c lam t (e.symm 1),
      ← he (e.symm 1), e.apply_symm_apply, one_mul, hinv]
  have hq := Representation.IntertwiningMap.isIntertwining
    (rightAction P c lam) (U.comp (R.integralGroup lam).subtype) q t (e.symm 1)
  change q (rightAction P c lam t (e.symm 1)) =
    U g⁻¹ (q (e.symm 1)) at hq
  rw [heq]
  exact hq

end BMSZ.Counting.Continuation.AV.Standards
