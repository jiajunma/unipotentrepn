import CombUnipotent.Homogeneous.LabelClass

/-! # The geometric reading and entry in the supplied analytic tower -/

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

theorem labelExpansion_prediction :
    fixedMarks hb _ (labelExpansion hb hi a) = Theory.GoodPacket.prediction hi _ a := by
  rw [labelExpansion_marks,label_prediction]

variable {T : Theory.Tower} {M : Theory.LiftPlan} {D : Theory.Charts T}
  (g : Theory.GoodPacket M D)

theorem labelClass_entry :
    D.Entry xs b C.gradingSignature (g.lift hi _ a).val
      (fixedMarks hb _ (labelExpansion hb hi a)) := by
  rw [labelExpansion_prediction]
  exact g.theorem_3_16_a hi _ a

theorem labelClass_cycle :
    readsCycle (O := orbitRanks C (bvCols xs (Counting.root b))) (dataCover_classical C b)
      b (SquareRoot.root C b) (labelClass hb hi a)
      (D.ac xs b C.gradingSignature (g.lift hi _ a).val) := by
  rw [(g.theorem_3_16_a hi _ a).cycle]
  exact labelClass_read hb hi a

include hb in
theorem labelClass_cycle_eq_iff :
    D.ac xs b C.gradingSignature (g.lift hi _ a).val =
      D.ac xs b C.gradingSignature (g.lift hi _ d).val ↔
      labelClass hb hi a = labelClass hb hi d := by
  rw [(g.theorem_3_16_a hi _ a).cycle,(g.theorem_3_16_a hi _ d).cycle,
    label_prediction,label_prediction,labelClass_eq_iff]

end BMSZ.Homogeneous
