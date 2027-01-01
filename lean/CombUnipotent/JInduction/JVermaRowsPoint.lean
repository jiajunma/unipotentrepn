import CombUnipotent.JInduction.JVermaRowsRight
import CombUnipotent.JInduction.JVermaRowsTest
import CombUnipotent.JInduction.JActionBoth
import CombUnipotent.JInduction.JActionTest
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JQuotModel
import CombUnipotent.JInduction.JPowerModel
import CombUnipotent.JInduction.JCentralModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {U W ι : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- The translated numerator test agrees with a second family exactly on the indicated central value. -/
theorem verma_supported_test_at (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (d : ℕ) [Fintype R.weyl] [FiniteDimensional ℂ W] (S : Representation ℂ R.weyl W) (i : S.IntertwiningMap (R.symmetric d)) (p : (Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] W) (f : U →ₗ[ℂ] (Powers.space (E := B.h) ⊤ d)) (q : (Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] U) (hp : ∀ x, p (i x) = x) (hf : ∀ y, q (f y) = y) (s : ι → MonoidAlgebra ℂ R.weyl) (v : ι → W) (m : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, (R.symmetric d).asAlgebraHom (s j) x = m j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (u : R.weyl) (g : R.integralGroup lam) (z : Coh (P.system c.χ lam)) (w : Coh (P.system c.χ lam)) (hr : vermaElement Z P c lam z * MonoidAlgebra.single g.val⁻¹ (1 : ℂ) ∈ supportedSpan s) (hw : vermaElement Z P c lam w ∈ supportedSpan s)  : (∀ (ν : B.Weight) (x : B.h), powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam z)) ((g.val⁻¹).val ν) (R.transpose u x) = powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam w)) ν x) ↔ centralColumn S * (MonoidAlgebra.single u (1 : ℂ) * vermaElement Z P c lam z * MonoidAlgebra.single g.val⁻¹ (1 : ℂ)) = centralColumn S * vermaElement Z P c lam w := by
  have ht := verma_supported_both Z P c lam s u g z hr
  have htest := verma_supported_test Z P c lam d S i p f q hp hf s v m ha hS hi
    ((Z.basis P c lam).action u (rightAction P c lam g z)) w ht hw
  constructor
  · intro hpoint
    have hEq := htest.mp (by
      funext ν x
      rw [verma_test_actions Z P c lam u g z d ν x]
      exact hpoint ν x)
    rw [verma_element_actions Z P c lam u g z] at hEq
    exact hEq
  · intro hEq ν x
    have hfun := htest.mpr (by
      rw [verma_element_actions Z P c lam u g z]
      exact hEq)
    have hx := congrFun (congrFun hfun ν) x
    rw [verma_test_actions Z P c lam u g z d ν x] at hx
    exact hx

end BMSZ.Counting.Continuation.AV.Standards
