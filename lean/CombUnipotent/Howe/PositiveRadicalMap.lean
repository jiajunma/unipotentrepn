import CombUnipotent.Howe.PositivePullback
import CombUnipotent.AC.HCQuotient

/-! # The actual projection to the radical quotient for JAMS Theorem 10.9 -/

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {X V G : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

/-- The projection is the original quotient map for the whole pair. -/
def radicalMap (B : Analysis.Positive.Form X) (h : M.Invariant B.ker) :
    HC.Projection M (HC.quotient h) :=
  ⟨B.ker.mkQ, HC.projection h, B.ker.mkQ_surjective⟩

end BMSZ.AC.PositiveQuotient
