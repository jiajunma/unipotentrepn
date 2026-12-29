import CombUnipotent.Homogeneous.PaintStart

/-! # The actual geometric recursion on virtual sums at any two matched spaces -/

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

variable (hp : MatchesPaint P t) (hc : MatchesPaint C t.tail)

/-- One application of (4.22), with the determinant before the lift and
the negative-grade determinant after the lift when the flags require them. -/
def paintLift : Expansion C t.tail →ₗ[ℤ] Expansion P t :=
  let pre := optionalDet (tail_realizes hc) (beforeLift t) 1 (before_type t)
  let mid := fixedLift (paint_dual_spaces hp hc) hp.1 (tail_valid hc) (painting_valid hp.2)
    (tail_good hc).1
  let post := optionalDet hp.1 (afterLift t) 0 (after_type t)
  post.comp (mid.comp (pre.comp (moveFixed C t.dual (tail_descent hc))))

theorem paintLift_nonneg {u : Expansion C t.tail} (hu : ∀ z, 0 ≤ u z) (z : Factors P t) :
    0 ≤ paintLift hp hc u z := by
  dsimp only [paintLift,LinearMap.comp_apply]
  apply optionalDet_nonneg
  apply fixedLift_nonneg
  apply optionalDet_nonneg
  exact moveFixed_nonneg _ _ hu

theorem paintLift_marks (u : Expansion C t.tail) :
    fixedMarks hp.1 _ (paintLift hp hc u) =
      paintMap t (fixedMarks hc.1 _ u) := by
  dsimp only [paintLift,paintMap,LinearMap.comp_apply]
  rw [optionalDet_output,fixedLift_good (paint_dual_spaces hp hc) hp.1 (tail_valid hc)
    (painting_valid hp.2) (paint_partition t) (painting_size hp.2) (tail_good hc),
    optionalDet_input,moveFixed_marks hc.1,hp.2]

theorem paintLift_step {u : Expansion C t.tail} (hu : fixedMarks hc.1 _ u = t.tail.cycle) :
    fixedMarks hp.1 _ (paintLift hp hc u) = t.cycle := by
  rw [paintLift_marks,hu]
  exact (paint_step t).symm

theorem paintLift_independent {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    {Q : ClassicalSpace T} (hq : MatchesPaint Q t.tail)
    {u : Expansion C t.tail} {v : Expansion Q t.tail}
    (hu : fixedMarks hc.1 _ u = fixedMarks hq.1 _ v) :
    paintLift hp hc u = paintLift hp hq v := by
  apply fixedMarks_injective hp.1
  rw [paintLift_marks,paintLift_marks,hu]

end BMSZ.Homogeneous
