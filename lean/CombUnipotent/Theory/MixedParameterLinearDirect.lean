import CombUnipotent.Theory.MixedParameterMatrixChange

/-! # The actual linear action at every inducing label -/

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

/-- Fix the linear point together with the scalar family and the
inputs used in the linear counting theorem. -/
structure Data (F : Linear.Family L) where
  series : Series F
  geometry : Variety F
  laws : Standard geometry series
  atlas : F.frame.Atlas F.rep
  regular : F.frame.Differentiated
  filtration : L.model.Filtration
  families : L.model.FamiliesA
  cartans : L.Cartans

namespace Data
variable (d : Data F)

abbrev segments := d.series.segments d.laws d.atlas d.regular

def index : Linear.Paint L ≃ F.Packet :=
  d.series.paints d.laws d.atlas d.regular d.filtration d.families d.cartans

def direct : GLUnitary.Family d.segments.problem where
  rep x := d.series.action (d.index.symm x)

theorem direct_apply (p : Linear.Paint L) : d.direct.rep (d.index p) = d.series.action p :=
  congrArg d.series.action (d.index.symm_apply_apply p)

def identifies (x : d.segments.problem.model.U) :
    Action.Match (d.direct.rep x) (d.segments.family.rep x) := by
  have h := congrArg d.segments.family.rep (d.index.apply_symm_apply x)
  rw [← h]
  exact TypeAPacket.inverse (d.segments.comparison (d.index.symm x))

def scalar (x : d.segments.problem.model.U) :
    Scalar d.series.integration (d.index.symm x) (d.direct.rep x) :=
  d.series.sections _

theorem full (x : d.segments.problem.model.U) : (d.scalar x).normalized.Full :=
  d.series.full _

theorem unitarizable (x : d.segments.problem.model.U) :
    UnitaryLift.Unitarizable (d.direct.rep x) :=
  (d.scalar x).unitarizable

end Data
end Segment

end BMSZ.Theory.MixedParameter
