import CombUnipotent.Theory.JAMSFormRelations

/-! # Opposite products and the highest line in the classical quotient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem form_scalar_from_kernel {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (z : ℂ)
    (hz : formQuadratic hc - algebraMap ℂ (f.U n) z ∈ f.kernel n l) {V : Type} [AddCommGroup V]
    [Module ℂ V] {d : f.U n →ₐ[ℂ] Module.End ℂ V} (hd : Killed l d) (v : V) :
    d (formQuadratic hc) v = z • v := by
  obtain ⟨I, hI, hk⟩ := hd
  refine ideal_scalar_action I.asIdeal d _ _ (fun u hu ↦ hk u (TwoSidedIdeal.mem_asIdeal.mp hu)) ?_ v
  exact TwoSidedIdeal.mem_asIdeal.mpr (hI.1.2.1 hz)

theorem projected_diagonal_sum {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl :
    l.length = n / 2) :
    (∑ i, ι ℂ (projectedUnit hc i i) * ι ℂ (projectedUnit hc i i)) - algebraMap ℂ (f.U n) (∑ i,
      projectedShift f n l i ^ 2) ∈ f.verma n l := by
  apply left_sum
  intro i
  exact left_scalar_square _ _ _ (projected_diagonal_relation hc hl i)

theorem projected_pair_relation {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl :
    l.length = n / 2) {i j : Fin n} (hij : i < j) :
    ι ℂ (projectedUnit hc i j) * ι ℂ (projectedUnit hc j i) + ι ℂ (projectedUnit hc j i) * ι ℂ
      (projectedUnit hc i j) - algebraMap ℂ (f.U n) (oppositeFactor f i j * (projectedShift f n
      l i - projectedShift f n l j)) ∈ f.verma n l := by
  rw [mul_sub (oppositeFactor f i j)]
  refine left_raise_lower _ _ _ _ _ _ _ (projected_raising_relation hc l hij)
    (left_scaled_relation _ _ (oppositeFactor f i j) _ (projected_diagonal_relation hc hl i))
    (left_scaled_relation _ _ (oppositeFactor f i j) _ (projected_diagonal_relation hc hl j)) ?_
  rw [enveloping_opposite hc i j, smul_sub]

theorem form_eigenvalue_shift {f : Family} {n : ℕ} (hc : classicalSize f n) (l : List ℤ) :
    formEigenvalue f (projectedShift f n l) = formScalar f n l := by
  have hr : ∀ i : Fin n, projectedShift f n l i.rev = -projectedShift f n l i :=
    fun i ↦ projected_shift_rev l i
  rw [← projected_square_coordinates (f := f) (n := n) l, formEigenvalue,
    reflected_diagonal_squares (projectedShift f n l) hr,
    reflected_off_split (f := f) (projectedShift f n l),
    reflected_linear_sum (projectedShift f n l) hr]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < n / 2
  · have hi : i < i.rev := (first_half_iff i).mp h
    simp only [if_pos h, if_pos hi, projected_shift_rev, ← classical_rho_correction hc i]
    ring
  · have hi : ¬ i < i.rev := mt (first_half_iff i).mpr h
    simp [h, hi]

end BMSZ.Theory.Paper.JAMS.Family
