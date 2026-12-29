import CombUnipotent.Homogeneous.LabelSource

/-! # The geometric class attached to a fixed-form label -/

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

open Counting.BlockSigns Stabilizer
variable (a d : Labels xs b C.gradingSignature)

theorem twist_permitted {z : Signs} (t : Labels xs b z) :
    (Theory.GoodIntegral.twist z t).val < twists xs b := t.2.isLt

def labelExpansion : AtForm C b xs :=
  twistedTerms hb (label_source hi _ a).1 (label_source hi _ a).2.symm
    (twist_permitted a)

theorem labelExpansion_marks :
    fixedMarks hb _ (labelExpansion hb hi a) = markedLabelCycle hi _ a := by
  rw [labelExpansion,twistedTerms_marks,label_mark]

theorem labelExpansion_nonneg (z : fixedPoints C b (bvCols xs (Counting.root b))) :
    0 ≤ labelExpansion hb hi a z :=
  twistedTerms_nonneg _ _ _ _ z

/-- The outer determinant applied to the class of (4.22). -/
def labelClass : Classes (orbitBundles (dataCover C b) (bvCols xs (Counting.root b))) :=
  fixedValue C b _ (labelExpansion hb hi a)

theorem labelClass_eq :
    labelClass hb hi a =
      cycleAt hb (label_source hi _ a).1 (label_source hi _ a).2.symm
        (twist_permitted a) := rfl

theorem labelClass_eq_iff :
    labelClass hb hi a = labelClass hb hi d ↔
      markedLabelCycle hi _ a = markedLabelCycle hi _ d := by
  rw [labelClass,labelClass,fixedValue_eq_iff hb,labelExpansion_marks,labelExpansion_marks]

theorem labelClass_read :
    readsCycle (O := orbitRanks C (bvCols xs (Counting.root b))) (dataCover_classical C b)
      b (SquareRoot.root C b) (labelClass hb hi a) (Theory.GoodPacket.prediction hi _ a) := by
  rw [label_prediction,← labelExpansion_marks hb hi]
  exact fixedValue_read hb (labelExpansion_nonneg hb hi a)

end BMSZ.Homogeneous
