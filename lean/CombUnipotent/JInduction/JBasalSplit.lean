import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalMap
import CombUnipotent.JInduction.JBasalSup
import CombUnipotent.JInduction.JBasalStrict
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The principal algebra space is the direct sum of the cell span and the strict span. -/
theorem verma_cell_split (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) : Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) = Submodule.span ℂ ((fun v => vermaElement Z P c lam ((Z.irreducible P c lam) v)) '' (Z.doubleCell P c lam u)) ⊔ Submodule.span ℂ ((fun v => vermaElement Z P c lam ((Z.irreducible P c lam) v)) '' (Z.strictCell P c lam u)) ∧ Disjoint (Submodule.span ℂ ((fun v => vermaElement Z P c lam ((Z.irreducible P c lam) v)) '' (Z.doubleCell P c lam u))) (Submodule.span ℂ ((fun v => vermaElement Z P c lam ((Z.irreducible P c lam) v)) '' (Z.strictCell P c lam u))) := by
  constructor
  · rw [verma_cell_sup Z P c lam u, Submodule.map_sup,
      verma_cell_span Z P c lam (Z.doubleCell P c lam u),
      verma_cell_strict Z P c lam u]
  · have h := verma_cell_map Z P c lam u
    rw [verma_cell_span Z P c lam (Z.doubleCell P c lam u),
      verma_cell_strict Z P c lam u] at h
    exact h

end BMSZ.Counting.Continuation.AV.Standards
