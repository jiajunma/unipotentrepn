import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketBitValue
import CombUnipotent.AC.PacketSecondAxis
import CombUnipotent.AC.PacketTwoBits
import CombUnipotent.AC.PacketCapacity

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open Orbit Counting Quaternionic SignatureCounts

variable {A : Type} [Finite A] {a b : ℤ}

/-- The two actual rank tests bound a fibre by its admissible columns and twists. -/
theorem orthogonal_fibre_bound
    (j : ℕ) (r : Bool) (p q m u v : ℤ)
    (ht : (p - 2 * m + v) + (q - 2 * m + u) = 2 * ((j : ℤ) + 1))
    (x y : A → Bool) (s₁ s₂ d₁ d₂ : A → ℤ)
    (hx : ∀ i, 0 ≤ p - 2 * m + s₁ i ∧ s₁ i ≤ v ∧
      (s₁ i = v → p - 2 * m + s₁ i = 0 → d₁ i = s₁ i) ∧
      (p - 2 * m + d₁ i = 0 → x i = false))
    (hy : ∀ i, 0 ≤ q - 2 * m + s₂ i ∧ s₂ i ≤ u - (if r then 1 else 0) ∧
      (s₂ i = u - (if r then 1 else 0) → q - 2 * m + s₂ i = 0 → d₂ i = s₂ i) ∧
      (q - 2 * m + d₂ i = 0 → y i = false))
    (h : ∀ i k, x i = x k → y i = y k → i = k) :
    Nat.card A ≤ capacity j r (p - 2 * m + v) (q - 2 * m + u) := by
  have hx' : ∀ i, (x i).toNat < choices (p - 2 * m + v) :=
    fun i => determinant_bit_bound (hx i).1 (hx i).2.1 (hx i).2.2.1 (hx i).2.2.2
  have hy' : ∀ i, (y i).toNat < choices (q - 2 * m + u - (if r then 1 else 0)) := by
    intro i
    rw [← shift_second_excess r q m u]
    exact determinant_bit_bound (hy i).1 (hy i).2.1 (hy i).2.2.1 (hy i).2.2.2
  rw [orthogonal_tail_capacity j r (p - 2 * m + v) (q - 2 * m + u) ht]
  exact two_bit_bound x y hx' hy' h

end BMSZ.AC.PacketDescent
