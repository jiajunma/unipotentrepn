import CombUnipotent.Analysis.PrincipalModelQuaternion

/-!
# The upper triangular matrices and their action on the Witt form
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open Real

def form (u v : Space) : Quat :=
  mul (adj u.1) v.2.2 + skew u.2.1 v.2.1 - mul (adj u.2.2) v.1

def n (x : Quat) (z : ℝ) (v : Space) : Space :=
  (v.1 + skew x v.2.1 + mul (upper x z) v.2.2, v.2.1 + mul x v.2.2, v.2.2)

theorem first_fixed (x : Quat) (z : ℝ) (q : Quat) : n x z (first q) = first q := by
  simp [n,first,skew,mul]
  change q + (0:Quat) + 0 = q
  simp

theorem zero (v : Space) : n 0 0 v = v := by
  simp [n,upper,center,skew,mul,adj]
  change (v.1 + (0:Quat) + 0,v.2.1 + 0,v.2.2) = v
  simp

theorem preserves_diag (t : ℝ) (u v : Space) :
    form (diagonal t u) (diagonal t v) = form u v := by
  simp only [form,diagonal,adj_smul,mul_smul_left,mul_smul_right,
    smul_smul,← exp_add,add_neg_cancel,neg_add_cancel,exp_zero,one_smul]

theorem preserves_n (x : Quat) (z : ℝ) (u v : Space) :
    form (n x z u) (n x z v) = form u v := by
  have h : mul (adj u.2.2) (mul (adj (upper x z)) v.2.2) +
      mul (adj u.2.2) (mul (skew x x) v.2.2) =
        mul (adj u.2.2) (mul (upper x z) v.2.2) := by
    rw [← mul_add_right,← mul_add_left,adj_upper]
  simp only [form,n,adj_add,adj_mul,adj_skew,mul_add_left,mul_add_right,
    mul_neg_left,skew_add_left,skew_add_right,skew_left_mul,skew_mul]
  rw [← mul_assoc' (adj u.2.2) (adj (upper x z)) v.2.2,← h,
    ← mul_assoc' (adj u.2.2) (skew x x) v.2.2]
  abel

theorem product (x y : Quat) (z w : ℝ) (v : Space) :
    n x z (n y w v) = n (x+y) (z+shear x y+w) v := by
  simp only [n,skew_add_right,skew_mul,skew_add_left,upper_add,mul_add_left]
  exact Prod.ext (by dsimp; abel) (Prod.ext (by dsimp; abel) rfl)

theorem conjugate (s : ℝ) (x : Quat) (z : ℝ) (v : Space) :
    n x z (diagonal s v) =
      diagonal s (n (exp (-s) • x) (exp (-(2*s))*z) v) := by
  have h : exp (-(2*s)) = exp (-s) ^ 2 := by rw [sq,← exp_add]; ring_nf
  have he : exp s * exp (-s)^2 = exp (-s) := by
    rw [sq,← _root_.mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  simp only [n,diagonal,h,upper_smul,skew_smul_left,mul_smul_left,mul_smul_right,
    smul_add,smul_smul,he,← exp_add,add_neg_cancel,exp_zero,one_smul]

theorem diag_mul (t s : ℝ) (v : Space) :
    diagonal t (diagonal s v) = diagonal (t+s) v := by
  simp only [diagonal,smul_smul,← exp_add,neg_add]

theorem multiply (t s : ℝ) (x y : Quat) (z w : ℝ) (v : Space) :
    diagonal t (n x z (diagonal s (n y w v))) =
      diagonal (t+s) (n (exp (-s) • x+y)
        (exp (-(2*s))*z+shear (exp (-s) • x) y+w) v) := by
  rw [conjugate,diag_mul,product]

end BMSZ.Analysis.Principal.Model.Witt
