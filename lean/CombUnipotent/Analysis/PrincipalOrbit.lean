import CombUnipotent.Analysis.PrincipalSeries
import CombUnipotent.Orbit.Doubling

/-!
# Nilpotent orbits for the principal series test

Young diagrams are given by their columns. The step from smooth
parabolic induction to a bound on associated varieties uses Proposition 9.5
of the paper as an external representation-theoretic input.
-/

namespace BMSZ.Analysis.Principal
open BMSZ.Orbit DualPart

/-- The zero orbit in the compact residual group, the nilpotent orbit
bounding the principal series, and the two successive target orbits. -/
def zeroCols : DualPart := [2]
def sourceCols : DualPart := [2,2,2]
def middleCols : DualPart := [2,2,2,2]
def targetCols : DualPart := [2,2,2,2,2]

theorem partitions :
    Partition (orthogonal source.kind) zeroCols ∧
    Partition (orthogonal source.kind) sourceCols ∧
    Partition (orthogonal middle.kind) middleCols ∧
    Partition (orthogonal target.kind) targetCols := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    simp [zeroCols,sourceCols,middleCols,targetCols,List.sortedGE_iff_pairwise,
      Parity,orthogonal,source,middle,target,PairParity]

/-- The two instances of parabolic induction and good descent used in the
test. Both applications of (9.34) are included. -/
theorem orbits :
    let κ := kappa middle.kind middle.dim source.dim
    κ = 2 ∧ zeroCols.sum + 2*κ = source.dim ∧
    sourceCols.sum = source.dim ∧ middleCols.sum = middle.dim ∧ targetCols.sum = target.dim ∧
    second zeroCols ≤ κ ∧ induceComplex source.kind κ zeroCols = sourceCols ∧
    Good middle.kind middleCols source.dim ∧ momentDescent middleCols source.dim = sourceCols ∧
    second sourceCols ≤ κ ∧ doubledOrbit middle.kind middleCols source.dim = targetCols ∧
    Good target.kind targetCols middle.dim ∧ momentDescent targetCols middle.dim = middleCols := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,rfl,⟨Or.inl rfl,rfl⟩,rfl,
    by decide,rfl,⟨Or.inl rfl,rfl⟩,rfl⟩

end BMSZ.Analysis.Principal
