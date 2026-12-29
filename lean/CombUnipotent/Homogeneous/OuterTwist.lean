import CombUnipotent.Homogeneous.CycleAtForm

/-! # The outer determinant in Propositions 4.11 and 4.12 -/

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

include he in
theorem outer_orthogonal (ha : decide (e = 1) = true) : b = .B ∨ b = .D := by
  have hv := of_decide_eq_true ha
  subst e
  unfold twists at he
  split at he
  next h => exact h.imp_right And.left
  contradiction

def outerDet : AtForm C b xs →ₗ[ℤ] AtForm C b xs :=
  optionalDet hb (decide (e = 1)) 1 (outer_orthogonal he)

theorem outerDet_marks (u : AtForm C b xs) :
    fixedMarks hb _ (outerDet hb he u) = linearPre e (fixedMarks hb _ u) := by
  rw [outerDet,optionalDet_input,inputMap,linearPre]
  simp only [decide_eq_true_eq]

theorem outerDet_nonneg {u : AtForm C b xs} (hu : ∀ z, 0 ≤ u z)
    (z : fixedPoints C b (bvCols xs (Counting.root b))) : 0 ≤ outerDet hb he u z :=
  optionalDet_nonneg _ _ _ _ hu z

theorem outerDet_zero (hz : (0 : Fin 2).val < twists xs b) :
    outerDet hb hz = LinearMap.id := by
  rw [outerDet,optionalDet,dite_eq_right (by decide)]

theorem outerDet_one (ho : (1 : Fin 2).val < twists xs b) :
    outerDet hb ho = twistData (xs := bvCols xs (Counting.root b))
      (dataCover_classical C b) hb (orthogonal_flags hb (outer_orthogonal ho rfl)).1 1 1 := by
  rw [outerDet,optionalDet,dite_eq_left (by decide)]

theorem outerDet_involution (u : AtForm C b xs) : outerDet hb he (outerDet hb he u) = u := by
  fin_cases e
  · rw [outerDet_zero hb he]
    rfl
  rw [outerDet_one hb he,twistData_twice]

end BMSZ.Homogeneous
