import CombUnipotent.AC.GradedLevels

/-! # A nonnegative grading with a central element of degree one -/

noncomputable section
namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {z : Parameter B}

/-- A nonnegative ring grading. The last condition records the degree
of the parameter. No commutativity assumption on the ring is needed. -/
structure Pieces (z : Parameter B) where
  part : ℕ → B →+ B
  split : ∀ x, ∃ n : ℕ, ∑ i ∈ Finset.range n, part i x = x
  same : ∀ i x, part i (part i x) = part i x
  other : ∀ {i j : ℕ}, i ≠ j → ∀ x, part i (part j x) = 0
  product : ∀ i j x y, part (i+j) (part i x * part j y) = part i x * part j y
  parameter : part 1 z.t = z.t

namespace Pieces
variable (D : Pieces z)

def Homogeneous (L : Ideal B) : Prop :=
  ∀ i x, x ∈ L → D.part i x ∈ L

theorem bounded (x : B) : ∃ n : ℕ, ∀ j, n ≤ j → D.part j x = 0 := by
  obtain ⟨n,h⟩ := D.split x
  refine ⟨n,fun j hj ↦ ?_⟩
  rw [← h,map_sum]
  exact Finset.sum_eq_zero fun i hi ↦
    D.other ((Finset.mem_range.mp hi).trans_le hj).ne' _

theorem mul_piece (i j a x) :
    D.part (i+j) (D.part i a * x) = D.part i a * D.part j x := by
  obtain ⟨n,h⟩ := D.split x
  rw [← h,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : j = k
  · subst k
    rw [D.same,D.product]
  rw [D.other he,mul_zero]
  exact (congrArg (D.part (i+j)) (D.product i k a x).symm).trans
    (D.other (fun e ↦ he (Nat.add_left_cancel e)) _)

theorem mul_small {i j : ℕ} (h : j < i) (a x : B) :
    D.part j (D.part i a * x) = 0 := by
  obtain ⟨n,hn⟩ := D.split x
  rw [← hn,Finset.mul_sum,map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  exact (congrArg (D.part j) (D.product i k a x).symm).trans (D.other (by omega) _)

theorem vanish (x : B) : D.part 0 (z.t*x) = 0 := by
  simpa only [D.parameter] using D.mul_small (show 0 < 1 by decide) z.t x

theorem shift (d : ℕ) (x : B) : D.part (d+1) (z.t*x) = z.t * D.part d x := by
  simpa only [D.parameter,Nat.add_comm 1 d] using D.mul_piece 1 d z.t x

theorem shift_pow (k d : ℕ) (x : B) :
    D.part (d+k) (z.t^k*x) = z.t^k * D.part d x := by
  induction k with
  | zero => simp only [pow_zero,one_mul,Nat.add_zero]
  | succ k ih => rw [pow_succ',mul_assoc,Nat.add_succ,D.shift,ih,mul_assoc]

/-- Use the very same projections in the saturation argument. -/
def degrees {H : Ideal B} (h : D.Homogeneous H) : Degrees z H where
  part := D.part
  decompose x := by
    obtain ⟨n,e⟩ := D.split x
    exact ⟨Finset.range n,e⟩
  times := D.mul_piece
  vanish := D.vanish
  up := D.shift
  homogeneous := h

end Pieces

end BMSZ.AC.Saturation
