import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalIdeal
import CombUnipotent.JInduction.JBasalStrictLeft
import CombUnipotent.JInduction.JBasalStrictRight
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- At a full integral subgroup the principal and strict spaces are two-sided ideals. -/
theorem verma_cell_ideals (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (hG : R.integralGroup lam = ⊤) (u : R.weyl) : (∀ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), (∀ b : MonoidAlgebra ℂ R.weyl, b * a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u)) ∧ (∀ b : MonoidAlgebra ℂ R.weyl, a * b ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u))) ∧ (∀ a ∈ Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u), (∀ b : MonoidAlgebra ℂ R.weyl, b * a ∈ Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u)) ∧ (∀ b : MonoidAlgebra ℂ R.weyl, a * b ∈ Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u))) := by
  exact ⟨verma_cell_ideal Z P c lam hG (Z.doubleSpan P c lam u) (Z.double_left P c lam u) (Z.double_stable P c lam u), verma_cell_ideal Z P c lam hG (Z.strictSpan P c lam u) (verma_cell_strict_left Z P c lam u) (verma_cell_strict_right Z P c lam u)⟩

end BMSZ.Counting.Continuation.AV.Standards
