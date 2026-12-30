import CombUnipotent.Howe.ScalarEvenValues
import CombUnipotent.Howe.ScalarEvenWords

/-! # The algebra in a closed invariant subspace -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open scoped Matrix ComplexConjugate
open SiegelLength

set_option maxHeartbeats 2600000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {L : Sections R} {m : ℕ}
variable (E : SiegelWitt.Basis u (form m))
variable (S : ScalarSection u 1 L) {r : ℝ}
  (hn : ∀ p, u.frame.native.char 1 p = ((‖(plane u.frame.native).det p‖ ^ r : ℝ) : ℂ))

theorem doubled (d : ℕ) (hr : 2*(r:ℂ) = 2*(d:ℂ)-1)
    (i j : Fin m) {I : Type} [DecidableEq I] (U : Finset I)
    (w : I → Fin m × Fin m) (a : R.native.K) :
    2 * response E r i j U w a =
      (2*(d:ℂ)-1) * (entry E (i,j) a * ∏ t ∈ U, entry E (w t) a) +
      2 * (∑ t ∈ U, entry E (i,(w t).2) a * entry E ((w t).1,j) a *
        ∏ p ∈ U.erase t, entry E (w p) a) -
      2 * (∑ t ∈ U, Matrix.single i j (1:ℂ) (w t).1 (w t).2 *
        ∏ p ∈ U.erase t, entry E (w p) a) := by
  let P := fun t ↦ ∏ p ∈ U.erase t, entry E (w p) a
  have he : (∑ t ∈ U, P t •
      (E.Z a (w t).1 j * E.Z a i (w t).2 - Matrix.single i j (1:ℂ) (w t).1 (w t).2)) =
      (∑ t ∈ U, E.Z a i (w t).2 * E.Z a (w t).1 j * P t) -
      (∑ t ∈ U, Matrix.single i j (1:ℂ) (w t).1 (w t).2 * P t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_eq_mul]
    ring
  unfold response
  rw [he,← hr]
  simp only [P,entry]
  ring

include hn in
/-- The differential relation holds inside the image of the closed subspace,
before any closure of that image is taken. -/
theorem derivative_rule {d : ℕ} (hr : 2*(r:ℂ) = 2*(d:ℂ)-1)
    {M : Submodule ℂ L.X} (hM : SiegelResidual.Subrepresentation L.τ M) :
    DerivativeRule d (entry E) (SiegelMinor.values S M) := by
  intro I _ U w i j hv
  obtain ⟨v,hv,h⟩ := hv
  have real := (single_coordinate (transpose m) (1 : Matrix (Fin m) (Fin m) ℂ) i j).2
  obtain ⟨u',hu,he⟩ := path_derivative E _ real S hM hv
  refine ⟨(2:ℂ) • u',M.smul_mem _ hu,?_⟩
  rw [map_smul]
  funext a
  have hv' : SiegelMinor.read S u' a = response E r i j U w a :=
    (he a).unique (word_derivative E S hn i j U w h real a)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
    Finset.sum_apply,Finset.prod_apply,hv']
  exact doubled E d hr i j U w a

include hn in
/-- Containing the unit section forces the entire coordinate algebra into
the compact values on the original section space. -/
theorem polynomial_values {d : ℕ} (hr : 2*(r:ℂ) = 2*(d:ℂ)-1)
    {M : Submodule ℂ L.X} (hM : SiegelResidual.Subrepresentation L.τ M)
    {v : L.X} (hv : v ∈ M) (he : ∀ a, S.compact v a = 1) :
    (Algebra.adjoin ℂ (Set.range (entry E))).toSubmodule ≤ SiegelMinor.values S M :=
  algebra_le d _ _ ⟨v,hv,funext he⟩ (derivative_rule E S hn hr hM)

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
