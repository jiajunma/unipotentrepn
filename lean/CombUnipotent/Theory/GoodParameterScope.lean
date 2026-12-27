import CombUnipotent.Theory.GoodParameterModel

/-! # The scoped model over the concrete signatures -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

namespace Catalog
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered D) (k : Parameter)

/-- The only changes to the scope add the verified tower and retain
the prescribed oscillator realization in the analytic rows. -/
abbrev scopeData : LocalData :=
  (M.tensors r.stable).bind (b.charts r) (verified D)

theorem registered : (b.scopeData r).enveloping (b.stage k).R :=
  (b.realForm k).registered

/-- The action test uses the original smooth category and the maximal
ideal evaluated at the given half-neutral element. -/
def Special : Action (M.G k.s k.z) → Prop :=
  Paper.Special (b.position k r) (M.atlas k.s k.z).cw (b.stage k).ideal

namespace Local
variable {b r} {p : Pairs M}
  {a : SmoothCategory (M.representatives r.stable) (b.charts r)}
  {d : Components (b.charts r) (M.representatives r.stable)}
  (l : b.Local r p a d) (h₀ : (M.tensors r.stable).ZeroSpace (b.charts r))

def model : ConstructionModel (b.scopeData r) (b.charts r) :=
  (transfer_families l.families).model l.scope (r.tower r.stable) a.seed h₀

end Local

end Catalog

end BMSZ.Theory.GoodParameter
