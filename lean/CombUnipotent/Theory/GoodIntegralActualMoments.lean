import CombUnipotent.Theory.GoodIntegralActualFlag
import CombUnipotent.Theory.GoodAbsoluteUniform
import CombUnipotent.Theory.GoodDoubleMomentEvery
import CombUnipotent.Theory.ActualIntegralSiegelPacket

/-! # The absolute and iterated integrals along one fixed lift plan -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

/-- Even a last row where there is no comparison flag has a nonempty
integral with its own radical, exponential moments and uniform limit. -/
def MeasuredSteps (L : LiftPlan) : Prop :=
  ∀ {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (w : Witness (L.rep p.tail)),
    Nonempty ((L.next p).Integral w) ∧
      ∀ I : (L.next p).Integral w,
        (L.next p).Identifies I ∧
        GoodAbsolute.Moments (L.obj p) (L.obj p.tail) x 0 I.matrix.integrand ∧
        GoodAbsolute.UniformLimit (L.next p) w I

theorem measured_steps (L : LiftPlan) : MeasuredSteps L := by
  intro x xs p w
  obtain ⟨h,f⟩ := L.integral p w
  exact ⟨h,fun I ↦ ⟨f I,GoodAbsolute.selected (L.next p) w I,
    GoodAbsolute.uniform_limit (L.next p) w I⟩⟩

/-- In the comparison with (7.8), the pair is the conjugate witness
already used in the calculation of the selected cycle. -/
def MeasuredFlag (L : LiftPlan) (i : Index L.toStages) (F : Flag i) : Prop :=
  let P := i.p.program (L.labels i.p) (L.labels i.p.tail) i.hd
  GoodDoubleMoment.Every P F.a.Z.family (Bar.witness (chain L i.p.tail))

theorem measured_flag (L : LiftPlan) (i : Index L.toStages) (F : Flag i) :
    MeasuredFlag L i F :=
  GoodDoubleMoment.every ((L.labels i.p).successor (L.labels i.p.tail)) _ _ _

end BMSZ.Theory.GoodIntegral.Actual
