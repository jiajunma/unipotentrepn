import CombUnipotent.Homogeneous.GeometricWeak
import CombUnipotent.Construction.Quasi
import CombUnipotent.Analysis.IntegralTenPainted

/-! # The geometric cycle of an extended painting at a specified signature -/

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

abbrev AtForm (C : ClassicalSpace V) (b : Analysis.Kind) (xs : DualPart) :=
  FixedData C b (bvCols xs (Counting.root b))

include hb hk hs in
omit [FiniteDimensional ℂ V] in
theorem matchesAt : MatchesPaint C p := ⟨hk.symm ▸ hb,hs⟩

include hk in
theorem shapeAt : paintShape p = bvCols xs (Counting.root b) := by
  rw [paintShape,hk]

def termsAt : AtForm C b xs :=
  moveFixed C hk (shapeAt hk) (geometricTerms (matchesAt hb hk hs))

theorem termsAt_marks : fixedMarks hb _ (termsAt hb hk hs) = p.cycle := by
  rw [termsAt,moveFixed_marks (matchesAt hb hk hs).1,geometricTerms_marks]

theorem termsAt_nonneg (z : fixedPoints C b (bvCols xs (Counting.root b))) :
    0 ≤ termsAt hb hk hs z :=
  moveFixed_nonneg _ _ (geometricTerms_nonneg _) _

theorem termsAt_self (h : MatchesPaint C p) :
    termsAt h.1 rfl h.2 = geometricTerms h := rfl

theorem beforeLift_eq (p : Paint xs) : beforeLift p = p.before := by cases p <;> rfl

theorem afterLift_eq (p : Paint xs) : afterLift p = p.after := by cases p <;> rfl

end BMSZ.Homogeneous
