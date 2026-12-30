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

end BMSZ.Theory.Paper.JAMS.Family
