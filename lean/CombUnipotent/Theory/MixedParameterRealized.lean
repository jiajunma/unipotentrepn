import CombUnipotent.Theory.MixedParameterUniform

/-! # Actual lifts and the class map on the mixed row -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [LocalAssumptions D] {M : Models} {b : Catalog D M}
  {r : M.Registered D} {f : Key → Bool} {k : Key} {L : A.Linear}

abbrev originalModel (v : b.Realized r) :=
  v.rows.model (b.zeroSpace r v.zero)

abbrev originalCategory (v : b.Realized r) :=
  Catalog.category r v.smooth

theorem same_lift (v : b.Realized r) (i : Parameter) (x : Labels i.xs i.s i.z) :
    ((originalModel v).lift i.orbit i.z x).val = v.label i x := rfl

namespace Sections
variable (q : Sections b r f k L) (v : b.Realized r)

abbrev smallerKey := reducedParameter k (q.fits (originalCategory v) (originalModel v))

/-- This is the actual source passed to normalized induction, before
using the comparison to deduce any cardinality on the target. -/
def pair (x : Paints k) : L.model.U × residual b r k :=
  (q.bad.gl.symm x.1,(originalModel v).lift k.orbit.good (reduced k.xs k.s k.z) x.2)

theorem pair_val (x : Paints k) : (q.pair v x).2.val = v.label (q.smallerKey v) x.2 :=
  same_lift v (q.smallerKey v) x.2

theorem pair_cycle (x : Paints k) :
    (b.charts r).ac (good k.xs k.s) k.s (reduced k.xs k.s k.z) (q.pair v x).2.val =
      GoodPacket.prediction k.orbit.good (reduced k.xs k.s k.z) x.2 :=
  (v.member (q.smallerKey v) x.2).2.2

variable (t : (q.family (originalCategory v) (originalModel v)).Registered)
  (m : Langlands.BlockData.Models (q.family (originalCategory v) (originalModel v)).ambient)
  (o : Second b r f k (scope b r))

include t m o in
theorem realized :
    ∃ e : Paints k ≃ Paper.Classes (intrinsic b k),
      ∀ x, let Y := M.rep k.s k.z (q.ind (q.pair v x))
        (∃ h : intrinsic b k Y, e x = Quotient.mk (Paper.iso _) ⟨Y,h⟩) ∧
        FromLevi k.s q.linear (q.bad.gl.symm x.1)
          (M.rep k.s (reduced k.xs k.s k.z) (v.label (q.smallerKey v) x.2)) Y ∧
        UnitaryLift.Unitarizable Y := by
  let a := originalCategory v
  let g := originalModel v
  refine ⟨q.paints a g t m o,fun x ↦ ?_⟩
  obtain ⟨h,e⟩ := q.paints_apply a g t m o x
  exact ⟨⟨h,e⟩,q.normalized g x,(q.actual a g t m o).2.2 _ h⟩

end Sections

end BMSZ.Theory.MixedParameter
