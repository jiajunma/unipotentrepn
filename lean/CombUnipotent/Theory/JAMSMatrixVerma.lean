import CombUnipotent.Theory.JAMSFlagRelations

/-! # Identification of the original left ideal after the diagonal shift -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module
open BMSZ.Counting.Continuation.AV

theorem matrix_verma {f : Family} {n : ℕ} (l : List ℤ) (R : (matrixFlag f n).Roots) (ν :
    (matrixFlag f n).Weight) (h : ∀ x : matrixDiagonal f n, (ν - R.rho) x = Family.weight l x.val)
    :
    R.relations ν = f.verma n l := by
  have hμ : ∀ y : matrixUpper f n, (ν - R.rho) (upperProjection f n y) = Family.weight l y.val :=
    fun y => (h (upperProjection f n y)).trans (projected_weight l y)
  change Submodule.span (f.U n) (Set.range (upperRelation (ν - R.rho))) = f.verma n l
  unfold Family.verma
  exact congrArg (Submodule.span (f.U n)) (relation_range l (ν - R.rho) hμ)

end BMSZ.Theory.Paper.JAMS.Family
