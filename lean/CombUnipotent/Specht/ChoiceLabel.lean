import CombUnipotent.Specht.JointTrace
import CombUnipotent.CountingProof.WeylCorrection

/-! # Cartan-oriented diagonal labels and their full lifts, including size zero -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired
variable {n : ℕ} (p : Nat.Partition n) (i : Branch)

/-- At rank zero both names refer to the only label. -/
def eigen (n : ℕ) (i : Branch) :=
  if n = 0 ∨ i = .I then direction (Fin n) true else -direction (Fin n) true

theorem eigen_cases (n : ℕ) (i : Branch) : eigen n i = 1 ∨ eigen n i = -1 := by
  rcases direction_cases (I := Fin n) true with h|h <;> unfold eigen <;> split <;> simp [h]

abbrev chosen := piece (youngMetric p) (eigen n i)

theorem chosen_simple : (chosen p i).IsIrreducible := by
  unfold chosen eigen
  by_cases h : n = 0 ∨ i = .I
  · rw [ite_eq_left h]
    exact selected_simple true p
  · rw [ite_eq_right h]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (mt Or.inl h))
    exact (selected_simple_pos true p).2

theorem chosen_test :
    inducedMultiplicity (intoStar (Fin n)) eta (chosen p i) = if n = 0 ∨ i = .I then 1 else 0 := by
  unfold chosen eigen
  by_cases h : n = 0 ∨ i = .I
  · rw [ite_eq_left h,ite_eq_left h]
    exact (selected_eta true p).1
  · rw [ite_eq_right h,ite_eq_right h]
    exact (selected_eta true p).2

theorem chosen_trace :
    (coind (even _).subtype (chosen p i)).character = (label (half _) p p).character := by
  by_cases h : n = 0
  · unfold chosen eigen
    rw [ite_eq_left (Or.inl h)]
    exact coind_selected _ p true
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
    exact coind_diagonal _ p _ (eigen_cases _ _)

theorem down_chosen :
    (down (coind (even _).subtype (chosen p i))).character =
      (evenLabel (half _) p p).character :=
  funext fun x ↦ congrFun (chosen_trace p i) x.val

theorem chosen_induced :
    finrank ℂ ((ind (intoStar (Fin n)) (characterLine eta)).IntertwiningMap (chosen p i)) =
      if n = 0 ∨ i = .I then 1 else 0 := by
  rw [ind_hom,chosen_test]

theorem lifted_induced :
    finrank ℂ ((ind (intoStar (Fin n)) (characterLine eta)).IntertwiningMap
      (down (coind (even _).subtype (chosen p i)))) = 1 := by
  rw [ind_hom,mult_same_char _ _ _ _ (down_chosen p i)]
  exact (even_eta (half _) p p true).trans (ite_eq_left rfl)

end BMSZ.Counting.Wreath
