import CombUnipotent.Homogeneous.SingletonMark

/-! # The exact marked image at a prescribed signature -/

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

variable (hq : Quasi xs (Counting.root b))

include hq in
theorem quasi_marks (z : Signs) :
    Function.Injective (markedLabelCycle hi z) ∧
      Set.range (markedLabelCycle hi z) = markedFibre b (bvCols xs (Counting.root b)) z := by
  cases hr : quaternionic b
  · have hd : markedFibre b (bvCols xs (Counting.root b)) z =
        DiagramFibre xs (Counting.root b) z := by
      rw [← markedFibre_bv,root_ordinary hr]
    rw [funext (markedLabelCycle_ordinary hi hr z),hd]
    exact quasi_labels hi hr hq z
  · refine ⟨?_,markedLabelCycle_range_star hi hr z⟩
    intro t u he
    rw [markedLabelCycle_star hi hr,markedLabelCycle_star hi hr] at he
    exact (starMarkedEquiv hi hr z).injective (Subtype.ext he)

include hq in
theorem quasi_label_mem :
    labelClass hb hi a ∈ classicalAOD (dataCover C b) (bvCols xs (Counting.root b)) := by
  rw [labelClass,fixedValue_single_iff hb,labelExpansion_marks,← (quasi_marks hi hq _).2]
  exact ⟨a,rfl⟩

include hq in
theorem quasi_label_injective : Function.Injective (labelClass hb hi) := by
  intro u v he
  exact (quasi_marks hi hq _).1 ((labelClass_eq_iff hb hi u v).mp he)

end BMSZ.Homogeneous
