import CombUnipotent.Howe.ClosedImages
import CombUnipotent.Howe.Consequences
import CombUnipotent.Analysis.NativeClosure

/-!
# Real Howe duality on the normalized Schrödinger pairs

A nonzero joint map between simple objects determines either member
up to continuous equivariant isomorphism given the other. For a fixed
pair of simple objects the space of joint maps has dimension at most
one. The statement uses the tensor convention of JAMS (3.16) and does
not assert occurrence at a specified level.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

/-- The two directions of the graph and multiplicity one for continuous maps. -/
theorem howe : P.howePair.Howe :=
  P.howe_of_strict (strict_projections P.source) (strict_projections P.target)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
