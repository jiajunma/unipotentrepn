import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.JOccType
import CombUnipotent.JInduction.JRightQuotLe
import CombUnipotent.JInduction.JCellZero
import CombUnipotent.JInduction.JRightQuotModel
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The strict image kills the leading column at the given order. -/
theorem verma_right_first_strict (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hG : R.integralGroup lam = ⊤) (hg : ∀ j ∈ Z.strictCell P c lam u, (Z.order P c lam u) < Z.order P c lam j) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) : ∀ a ∈ Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u), (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation.asAlgebraHom a = 0 := by
  obtain ⟨_, _, i, _, q, _, _, hk⟩ :=
    verma_cell_first_type Z P c lam u hG hg v f hv hf hc hl hr
  intro a ha
  obtain ⟨y, hy, rfl⟩ := ha
  apply (hk _ ⟨y, verma_right_quotient_le Z P c lam u hy, rfl⟩).mp
  exact verma_strict_vanish Z P c lam u (Z.order P c lam u) hg _ ⟨y, hy, rfl⟩

end BMSZ.Counting.Continuation.AV.Standards
