import CombUnipotent.Homogeneous.PaintSpace

/-! # Evaluation of (4.22) at empty dual input on any matching space -/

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

variable {q : Paint []} (hq : MatchesPaint C q)

include hq in
theorem start_size : finrank ℂ V ≤ 1 := by
  rw [← C.gradingSignature_sum,hq.2]
  exact paint_empty_size q

def paintStart : Expansion C q :=
  moveFixed C rfl (paint_empty_shape q).symm
    (initial hq.1 (painting_valid hq.2) (start_size hq))

theorem paintStart_nonneg (z : Factors C q) : 0 ≤ paintStart hq z :=
  moveFixed_nonneg _ _ (initial_nonneg _ _ _) z

theorem paintStart_marks : fixedMarks hq.1 _ (paintStart hq) = q.cycle := by
  rw [paintStart,moveFixed_marks hq.1,initial_marks,paint_origin,hq.2]

theorem paintStart_single :
    ∃ z : Factors C q, paintStart hq = Finsupp.single z 1 := by
  suffices ∀ {ys : DualPart} (e : initialShape q.kind = ys),
      ∃ z : fixedPoints C q.kind ys, moveFixed C (b := q.kind) rfl e
        (initial hq.1 (painting_valid hq.2) (start_size hq)) = Finsupp.single z 1 from
    this (paint_empty_shape q).symm
  rintro ys rfl
  exact ⟨initialPoint _ _ _,rfl⟩

end BMSZ.Homogeneous
