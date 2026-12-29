import CombUnipotent.Theory.GoodIntegralOscillatorBuild
import CombUnipotent.Theory.GoodIntegralActualFlag

/-! # A family of Siegel flags determined by the given real-form catalog -/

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

def ofRaw {L : Stages} (i : Index L) (z : SignatureData.Raw (program L i.p i.hd)) :
    Flag i :=
  let a := OscillatorChoice.ofRaw h z
  let P := program L i.p i.hd
  ⟨a,picked P,a.Z.family.coordinates (picked P) P.setup P.member⟩

/-- At every index take the painted member of the simultaneous
comparison. Both covers and the comparison flag come from the catalog. -/
def choices : Choices (forms b).stages :=
  fun i ↦
    let a := forPaint h (forms b) i.p i.hd
    let P := program (forms b).stages i.p i.hd
    ⟨a,picked P,a.Z.family.coordinates (picked P) P.setup P.member⟩

variable (i : Index (forms b).stages)

theorem chooses : (choices b h i).a = forPaint h (forms b) i.p i.hd := rfl

theorem selects : (choices b h i).k = picked (program (forms b).stages i.p i.hd) := rfl

theorem selected_group :
    (choices b h i).a.Z.S (choices b h i).k =
      ((forms b).stages.obj i.p).toClassicalGroup :=
  (choices b h i).a.same

theorem ambient_group :
    (choices b h i).problem.R.sig = SignatureData.doubled ((forms b).stages.obj i.p).sig :=
  forPaint_large h (forms b) i.p i.hd

theorem final_group :
    (choices b h i).problem.U.sig = SignatureData.last (program (forms b).stages i.p i.hd) :=
  forPaint_small h (forms b) i.p i.hd

end Actual

end BMSZ.Theory.GoodIntegral
