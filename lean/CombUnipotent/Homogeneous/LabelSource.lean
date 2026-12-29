import CombUnipotent.Homogeneous.TwistedForm
import CombUnipotent.Theory.GoodIntegralLabels
import CombUnipotent.MYD.StarMarkLabels

/-! # Evaluating the analytic tower and marked recursion on (3.8) -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

open Counting Construction DualPart

variable (hb : Realizes C b) (hi : OrbitInput xs (Counting.root b))
  (hk : p.kind = b) (hs : C.gradingSignature = p.sign)
  {e : Fin 2} (he : e.val < twists xs b)

open Counting.BlockSigns
variable (z : Signs) (a : Labels xs b z)

theorem label_source : (Theory.GoodIntegral.source hi z a).kind = b ∧
    (Theory.GoodIntegral.source hi z a).sign = z := by
  rw [Theory.GoodIntegral.source]
  split
  next h => exact ⟨(Theory.starInput hi h z a).kind,(Theory.starInput hi h z a).sign⟩
  next h => exact (nodeEquiv hi (Bool.eq_false_iff.mpr h) z a.1).property

theorem label_mark :
    linearPre (Theory.GoodIntegral.twist z a) (Theory.GoodIntegral.source hi z a).cycle =
      markedLabelCycle hi z a := by
  rw [Theory.GoodIntegral.source]
  split
  next h =>
    rw [Theory.GoodIntegral.star_twist z a h,linearPre,ite_eq_right (by decide),
      LinearMap.id_apply,(Theory.starInput hi h z a).prediction,markedLabelCycle,
      labelCycle_star hi h]
    rfl
  next h =>
    rw [markedLabelCycle_ordinary hi (Bool.eq_false_iff.mpr h),Theory.ordinary_cycle]
    rfl

theorem label_prediction :
    Theory.GoodPacket.prediction hi z a = markedLabelCycle hi z a := by
  rw [Theory.GoodPacket.prediction]
  split
  next h => rw [markedLabelCycle,labelCycle_star hi h]; rfl
  next h => rw [markedLabelCycle_ordinary hi (Bool.eq_false_iff.mpr h)]; rfl

end BMSZ.Homogeneous
