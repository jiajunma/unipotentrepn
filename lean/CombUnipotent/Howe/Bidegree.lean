import CombUnipotent.Howe.OneGrade
import CombUnipotent.Howe.Rectangular

/-!
# Bidegrees on two complementary summands

The first variable parametrizes coherent inputs. The second is the
argument of an output polynomial. The degrees add under products and
can be recovered independently by rescaling the two variables.
-/

noncomputable section
namespace BMSZ.Howe
open Module

structure Split (E : Type*) [AddCommGroup E] [Module ℂ E] where
  pos : End ℂ E
  neg : End ℂ E
  sum : ∀ x, pos x + neg x = x
  project : ∀ x, pos (pos x) = pos x

namespace Split
variable {E : Type*} [AddCommGroup E] [Module ℂ E] (P : Split E)

theorem pos_neg (x : E) : P.pos (P.neg x) = 0 := by
  have h := P.sum x
  apply_fun P.pos at h
  rwa [map_add, P.project, add_eq_left] at h

theorem neg_pos (x : E) : P.neg (P.pos x) = 0 := by
  have h := P.sum (P.pos x)
  rwa [P.project, add_eq_left] at h

theorem neg_neg (x : E) : P.neg (P.neg x) = P.neg x := by
  have h := P.sum (P.neg x)
  rwa [P.pos_neg, zero_add] at h

theorem pos_sum (x y : E) : P.pos (P.pos x + P.neg y) = P.pos x := by
  rw [map_add, P.project, P.pos_neg, add_zero]

theorem neg_sum (x y : E) : P.neg (P.pos x + P.neg y) = P.neg y := by
  rw [map_add, P.neg_pos, P.neg_neg, zero_add]

def bigrade (i j : ℕ) := side P.pos i * side P.neg j

theorem bigrade_total (i j : ℕ) : P.bigrade i j ≤ homogeneous E (i+j) := by
  rw [← side_id, ← side_mul]
  unfold bigrade
  refine Submodule.mul_le.mpr fun a ha b hb ↦ Submodule.mul_mem_mul ?_ ?_
  · rw [side_id]
    exact side_le _ _ ha
  rw [side_id]
  exact side_le _ _ hb

theorem bigrade_mul (i j a b : ℕ) :
    P.bigrade i j * P.bigrade a b = P.bigrade (i+a) (j+b) := by
  unfold bigrade
  rw [← side_mul, ← side_mul, mul_mul_mul_comm]

theorem bigrade_pow (i j n : ℕ) : P.bigrade i j ^ n = P.bigrade (i*n) (j*n) := by
  induction n with
  | zero => simp [bigrade, side]
  | succ n ih => rw [pow_succ, ih, bigrade_mul, Nat.mul_succ, Nat.mul_succ]

theorem bigrade_positive (i : ℕ) : P.bigrade i 0 = side P.pos i := by
  simp [bigrade, side]

theorem bigrade_negative (j : ℕ) : P.bigrade 0 j = side P.neg j := by
  simp [bigrade, side]

theorem bigrade_scale {i j : ℕ} {f : E → ℂ} (h : f ∈ P.bigrade i j)
    (a b : ℂ) (x : E) :
    f (a • P.pos x + b • P.neg x) = (a ^ i * b ^ j) * f x := by
  unfold bigrade at h
  refine Submodule.mul_induction_on h ?_ ?_
  · intro g hg u hu
    rw [Pi.mul_apply, Pi.mul_apply, side_scale hg (x := a • P.pos x + b • P.neg x) (y := x) (c := a) (by
      rw [map_add, map_smul, map_smul, P.project, P.pos_neg, smul_zero, add_zero]),
      side_scale hu (x := a • P.pos x + b • P.neg x) (y := x) (c := b) (by
        rw [map_add, map_smul, map_smul, P.neg_pos, P.neg_neg, smul_zero, zero_add]),
      mul_mul_mul_comm]
  · intro g u hg hu
    rw [Pi.add_apply, Pi.add_apply, hg, hu, mul_add]

def Stable (G : Set (End ℂ E)) : Prop :=
  Centralizes G P.pos ∧ Centralizes G P.neg

end Split
end BMSZ.Howe
