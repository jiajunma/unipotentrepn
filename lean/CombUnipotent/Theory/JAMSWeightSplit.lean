import CombUnipotent.Theory.JAMSReflectedSum

/-! # Splitting the actual scalar into its prescribed weight and the half sum -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Finset

theorem classical_weight_split {f : Family} {n : ℕ} (hc : classicalSize f n) (l : List ℤ) (hl :
    l.length = n / 2) (x : f.Lie n) :
    weight l x = (∑ i : Fin n, if i.val < n / 2 then ((l.getD i.val 0 : ℂ) / 2) * x.val i i else
      0) - (2 : ℂ)⁻¹ * ∑ p ∈ classicalSlots f n, (x.val p.1 p.1 - x.val p.2 p.2) := by
  unfold weight
  rw [hl]
  rw [reflected_slot_sum hc (fun i ↦ x.val i i) (classical_diagonal_rev hc x)]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i.val < n / 2
  · simp only [if_pos h]
    rw [Int.cast_sub]
    ring
  · simp [h]

end BMSZ.Theory.Paper.JAMS.Family
