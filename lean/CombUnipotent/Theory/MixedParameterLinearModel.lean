import CombUnipotent.Theory.MixedParameterLinearScalar

/-! # Normalized induction of the scalar on the actual block parabolic -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open MeasureTheory
open GLUnitary (parabolic inducing)
variable {q : Bool} {xs : DualPart} {hs : xs.SortedGE}
  {p : A.Paint q (diagram xs hs)} {I : Integration q xs}
  {X : Action (GLUnitary.Group q xs)}

namespace Scalar
variable (m : Scalar I p X)

def normalized : AtLevi I (MonoidHom.id _) (GLUnitary.line (inducing q p)) X where
  realize := m.realize
  faithful := m.faithful
  covariance a g x := by
    change m.realize x (a*g) =
      (Real.sqrt (I.δ a) : ℂ) * (inducing q p a * m.realize x g)
    rw [m.formula,scalar_eq,mul_assoc]
  translate := m.translate

def sectionModel : GLUnitary.FromCharacter (parabolic q xs) (inducing q p) X where
  K := K q xs
  dk := Measure.haar (G := K q xs)
  split := I
  sections := m.normalized.sections
  identity := rfl

include m in
theorem unitarizable : UnitaryLift.Unitarizable X :=
  m.sectionModel.unitary (GLUnitary.inducing_norm q p)

def along {X' : Action (GLUnitary.Group q xs)} (e : Action.Match X' X) :
    Scalar I p X' where
  realize := (m.normalized.along e).realize
  faithful := (m.normalized.along e).faithful
  formula a g x := m.formula a g (e.f x)
  translate := (m.normalized.along e).translate

end Scalar
end Segment

end BMSZ.Theory.MixedParameter
