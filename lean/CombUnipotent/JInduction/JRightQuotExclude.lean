import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.JRightQuotLiftRight
import CombUnipotent.JInduction.JDualExclude
import CombUnipotent.JInduction.JRightQuotModel
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Other supported duals from the full right quotient cannot occur through the given order. -/
theorem verma_right_quotient_exclude (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hG : R.integralGroup lam = ⊤) (hg : ∀ j ∈ Z.strictCell P c lam u, (Z.order P c lam u) < Z.order P c lam j) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) (hb : ∀ j ∈ Z.doubleCell P c lam u, (Z.order P c lam u) ≤ Z.order P c lam j) [FiniteDimensional ℂ X] (U : Representation ℂ R.weyl X) (hU : U.IsIrreducible) (i : Representation.IntertwiningMap (U.comp (R.integralGroup lam).subtype) (Z.cellRightQuotient P c lam u)) (hi : i ≠ 0) (hn : ¬ Nonempty (Representation.Equiv U.dual (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation)) : ∀ e ≤ (Z.order P c lam u), finrank ℂ (U.dual.IntertwiningMap (R.symmetric e)) = 0 := by
  obtain ⟨j, hj, him⟩ := verma_right_quotient_lift Z P c lam u (U.comp (R.integralGroup lam).subtype) i hi
  exact verma_right_dual_exclude Z P c lam u hG hg v f hv hf hc hl hr hb U hU j hj him hn

end BMSZ.Counting.Continuation.AV.Standards
