import CombUnipotent.Theory.GoodIntegralOscillatorChoices
import CombUnipotent.Theory.GoodIntegralOscillatorRepeated
import CombUnipotent.Theory.SiegelVacuumRows

/-! # The selected and all auxiliary Rallis quotients on the catalog flags -/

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

def initial : Raw (program (forms b).stages i.p i.hd) :=
  raw _ ((forms b).covers i.p) ((forms b).covers i.p.tail)
    (GoodOscillator.dual_type ((forms b).stages.labels i.p) ((forms b).stages.labels i.p.tail))

theorem generated : choices b h i = ofRaw h i (initial b i) := rfl

variable (k : Source (program (forms b).stages i.p i.hd))

theorem upper :
    OscillatorChoice.Rallis.Conclusion ((choices b h i).a.Z.d k).ambient :=
  (initial b i).actual h k

theorem kernel :
    let P := program (forms b).stages i.p i.hd
    let F := (choices b h i).a.Z.family
    (SiegelVacuum.average (F.d k) (SiegelVacuum.upper P.setup k F)).ker =
      relations (Symplectic.source (F.d k).ambient) :=
  (initial b i).kernel h k

theorem repeated {j : Source (program (forms b).stages i.p i.hd)}
    (e : k.val.1 = j.val.1) :
    HEq ((choices b h i).a.Z.d k) ((choices b h i).a.Z.d j) :=
  same_diagram _ ((forms b).covers i.p) ((forms b).covers i.p.tail)
    (GoodOscillator.dual_type ((forms b).stages.labels i.p)
      ((forms b).stages.labels i.p.tail)) h e

end Actual

end BMSZ.Theory.GoodIntegral
