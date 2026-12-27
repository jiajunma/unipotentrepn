import CombUnipotent.Theory.MixedParameterMatrixPair

/-! # The determinant permutations on the two catalogs -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
variable {D : LocalData} [LocalAssumptions D] {M : Models} {b : Catalog D M}
  (r : M.Registered D) (f : Key → Bool) (k : Key) (a : b.Categories)

include a in
theorem target_closed : (M.atlas k.s k.z).Closed (det (position b r f k)) := by
  unfold det
  rw [same_group]
  exact (a k.s k.z k.valid).twists (FinalTwist.determinant (stage b k (f k)))
    (FinalTwist.square (stage b k (f k)))

variable {k} (p : Flag b k)

theorem smaller_group : (p.smaller r f).group = (b.realForm (reducedParameter k p.fits)).chart :=
  (include_group b r f (b.position (reducedParameter k p.fits) r)).trans
    (b.sameGroup r (reducedParameter k p.fits) 0)

include a in
theorem smaller_closed : (M.atlas k.s (reduced k.xs k.s k.z)).Closed (det (p.smaller r f)) := by
  unfold det
  rw [p.smaller_group r f]
  exact (a _ _ (reducedParameter k p.fits).valid).twists
    (FinalTwist.determinant (b.stage (reducedParameter k p.fits)))
    (FinalTwist.square (b.stage (reducedParameter k p.fits)))

end Flag

end BMSZ.Theory.MixedParameter
