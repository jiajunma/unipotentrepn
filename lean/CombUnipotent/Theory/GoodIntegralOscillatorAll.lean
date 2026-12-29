import CombUnipotent.Theory.GoodIntegralOscillatorIso
import CombUnipotent.Theory.GoodIntegralOscillatorBoundary
import CombUnipotent.Theory.GoodIntegralOscillatorTests

/-! # The normalized Haar metric on every row of the actual choices -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open scoped Classical ComplexConjugate

namespace Actual

open OscillatorChoice

variable {D : LocalData} {M : Models} (b : Catalog D M)
  [LocalAssumptions (core D)] (h : OscillatorChoice.Rallis.ClassicalInput)
  (i : Index (forms b).stages)

open OscillatorChoice.SignatureData

variable (k : Source (program (forms b).stages i.p i.hd))

theorem haar_unitary :
    let P := program (forms b).stages i.p i.hd
    let F := (choices b h i).a.Z.family
    UnitaryForm (fun g ↦ OscillatorChoice.Rallis.residual (F.d k).ambient g)
      (OscillatorChoice.Rallis.Average.haar (F.d k) (SiegelVacuum.upper P.setup k F)) := by
  let P := program (forms b).stages i.p i.hd
  let F := (choices b h i).a.Z.family
  have he := SiegelVacuum.size P.setup k F
  exact OscillatorChoice.Rallis.Average.unitary _ _ (F.phase k) h (he.symm ▸ P.setup.size)

theorem haar_strict (x : Model ((choices b h i).a.Z.n k)) :
    let P := program (forms b).stages i.p i.hd
    let F := (choices b h i).a.Z.family
    0 < (SiegelVacuum.average (F.d k) (SiegelVacuum.upper P.setup k F) x (bar x)).re ↔
      x ∉ relations (Symplectic.source (F.d k).ambient) :=
  OscillatorChoice.Rallis.Average.strict_of_unitary _ _ (haar_unitary b h i k) x

end Actual

end BMSZ.Theory.GoodIntegral
