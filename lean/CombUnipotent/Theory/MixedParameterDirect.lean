import CombUnipotent.Theory.MixedParameterFlagMeasure
import CombUnipotent.Theory.MixedParameterLinearDirect

/-! # Ordinary and genuine induction directly from the linear paintings -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  {L : A.Linear} {F : TypeAPacket.Linear.Family L}

namespace Flag
variable {b : Catalog D M} {k : Key} (p : Flag b k) (r : M.Registered D) (f : Key → Bool)

abbrev direct (d : Segment.Data F) (rows : L.rows = bad k.xs k.s)
    (field : L.quaternionic = quaternionic k.s) (A : Integration (position b r f k) p.P)
    (Z : TypeAPacket.Linear.Paint L × residual b r k → Action (M.G k.s k.z)) :=
  AtMatrix (L := d.segments.problem) (S := stage b k (f k))
    (R := b.stage (reducedParameter k p.fits)) p.iso p.smaller_sign
    (field.trans (congrArg quaternionic (kind b k _).symm))
    (p.dim.trans (congrArg List.sum rows.symm))
    (model b k).cover (b.realForm (reducedParameter k p.fits)).cover d.direct
    (position b r f k) (p.smaller r f) A
    (fun x ↦ Z (d.index.symm x.1,residual_classes b r f k x.2))

end Flag

/-- Give the actual outer actions on paintings of the linear diagram
and original residual classes. No ambient labels are needed. -/
structure Direct (b : Catalog D M) (r : M.Registered D) (f : Key → Bool) (k : Key)
    (d : Segment.Data F) (p : Flag b k) where
  rows : L.rows = bad k.xs k.s
  field : L.quaternionic = quaternionic k.s
  action : TypeAPacket.Linear.Paint L × residual b r k → Action (M.G k.s k.z)
  smooth : ∀ x, action x ∈ (M.atlas k.s k.z).cw
  models : p.direct r f d rows field (Flag.integral (position b r f k) p.iso) action

namespace Direct
variable {D : LocalData} [LocalAssumptions D] {M : Models} {b : Catalog D M}
  {r : M.Registered D} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F} {p : Flag b k}
  (H : Direct b r f k d p)

/-- The choice of compact factors is derived on the actual group.
The same factorization is used for every inducing label. -/
abbrev integration (_ : Direct b r f k d p) : Flag.Integration (position b r f k) p.P :=
  Flag.integral (position b r f k) p.iso

theorem integration_modulus (a : Flag.groupQ (position b r f k) p.P) :
    letI : LocallyCompactSpace (Flag.groupQ (position b r f k) p.P) :=
      (Flag.groupQ_closed (position b r f k) p.P).locallyCompactSpace
    H.integration.δ a = (MeasureTheory.Measure.modularCharacter a : ℝ) :=
  Flag.integral_modulus _ _ a

def matrix : MatrixBundle b r f k d.segments p where
  rows := H.rows
  field := H.field
  filtration := d.filtration
  families := d.families
  cartans := d.cartans
  action x := H.action (d.index.symm x.1,x.2)
  smooth x := H.smooth (d.index.symm x.1,x.2)
  integration := H.integration
  models := Flag.AtMatrix.change H.models d.identifies

theorem full (hs : k.s ≠ .M)
    (a : ∀ x, (Flag.AtMatrix.ordinary H.models hs x).model.Full) :
    H.matrix.Full hs :=
  fun x ↦ Flag.AtMatrix.change_full H.models d.identifies hs x (a x)

end Direct

end BMSZ.Theory.MixedParameter
