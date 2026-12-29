import CombUnipotent.Theory.JAMSRootCounts
import CombUnipotent.Theory.JAMSLinearCoordinates
import CombUnipotent.Symmetric.MarkedParityWeight

/-! # The doubled rho sum, half weights and the linear diagonal formula -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

theorem positive_sum_twiceRho {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ
    V) (d : diagonalLie B) :
    (∑ α ∈ positives B (Equiv.refl _), α d) = ∑ i, (Family.linear.twiceRho n i.val : ℂ) *
      coordinate B i d := by
  rw [positive_sum_coordinates B d, root_sum_split (fun i ↦ coordinate B i d),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [upper_count (fun i ↦ coordinate B i d) i,
    lower_count (fun i ↦ coordinate B i d) i, ← sub_mul, signed_count]

theorem linear_rho_sum {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B
    : Basis (Fin n) ℂ V) (d : diagonalLie B) :
    (roots B (Equiv.refl _)).rho d = (2 : ℂ)⁻¹ * ∑ α ∈ positives B (Equiv.refl _), α d := by
  change ((2 : ℂ)⁻¹ • ∑ α ∈ positives B (Equiv.refl _), α) d = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]

theorem linear_half_sum {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B
    : Basis (Fin n) ℂ V) (l : List ℤ) (d : diagonalLie B) :
    halfWeight B (Equiv.refl _) (listEntry l) d = ∑ i, ((l.getD i.val 0 : ℂ) / 2) * coordinate B
      i d := by
  change numberedWeight B (Equiv.refl _) (fun i ↦ (listEntry l i : ℂ) / 2) d = _
  rw [numberedWeight_eq, xi_weight]
  exact weight_apply B (fun i ↦ (l.getD i.val 0 : ℂ) / 2) d

theorem linear_weight_sum {n : ℕ} {l : List ℤ} (hl : l.length = n) (x : Family.linear.Lie n) :
    Family.weight l x = (∑ i : Fin n, ((l.getD i.val 0 : ℂ) / 2) * x.val i i) - (2 : ℂ)⁻¹ * ∑ i
      : Fin n, (Family.linear.twiceRho n i.val : ℂ) * x.val i i := by
  unfold Family.weight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [if_pos (show i.val < l.length by rw [hl]; exact i.isLt), Int.cast_sub]
  ring

end BMSZ.Theory.Paper.JAMS.Family
