import CombUnipotent.Theory.MixedParameterLinearVariety

/-! # The scalar family and the classical input on linear induction -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open TypeAPacket
variable {L : A.Linear} {F : Linear.Family L}

/-- One change of variables on the standard compact matrix group,
and a full space of normalized sections for each character. -/
structure Series (F : Linear.Family L) where
  integration : Integration L.quaternionic L.rows
  action : Linear.Paint L → Action (Linear.Group L)
  sections : ∀ p, Scalar integration p (action p)
  full : ∀ p, (sections p).normalized.Full
  member : ∀ p, action p ∈ F.frame.cw

/-- Standard inputs at the level of block induction. The uniqueness
input only concerns real blocks up to permutation. -/
structure Standard (d : Variety F) (S : Series F) : Prop where
  simple : ∀ p, (S.action p).Simple
  unique : UniqueFactors L.quaternionic S.action
  center : ∀ p, ∀ q : F.frame.Regular (S.action p),
    Infinitesimal q.d (Subalgebra.center ℂ F.frame.R).val
      (F.frame.hc (weights L.quaternionic L.rows))
  induced : ∀ p, ∀ T ∈ d.points (S.action p), Nonempty (Lowered T
    ((sizes L.quaternionic L.rows).map (degree L.quaternionic)))

namespace Series
variable {d : Variety F} (S : Series F)

theorem unitarizable (p : Linear.Paint L) : UnitaryLift.Unitarizable (S.action p) :=
  (S.sections p).unitarizable

variable (a : Standard d S)
include a

theorem central (p : Linear.Paint L) (q : F.frame.Regular (S.action p)) :
    q.Central L.rows := by
  have h := a.center p q
  rw [weights_eq _ p] at h
  exact h

theorem variety (p : Linear.Paint L) : support L (d.points (S.action p)) :=
  from_flags p _ (a.induced p)

theorem bound (p : Linear.Paint L) (q : F.frame.Regular (S.action p)) : F.bound (S.action p) :=
  (d.reads _ (S.member p) (a.simple p) q (S.central a p q)).mpr (S.variety a p)

end Series
end Segment

end BMSZ.Theory.MixedParameter
