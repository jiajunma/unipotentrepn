import CombUnipotent.Analysis.PrincipalModel

/-!
# Coordinates on the quaternionic Witt cell

The two complex entries of x represent the first row of its complex
matrix. The middle skew form has coefficient i. Its cross term in the
central coordinate of the unipotent radical is real.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open Real
open scoped ComplexConjugate

def mul (x y : Quat) : Quat :=
  (x.1*y.1 - x.2*conj y.2, x.1*y.2 + x.2*conj y.1)
def adj (x : Quat) : Quat := (conj x.1, -x.2)
def center (t : ℝ) : Quat := (t,0)
def skew (x y : Quat) : Quat := mul (adj x) (Complex.I • y)
def upper (x : Quat) (z : ℝ) := center z + (2:ℝ)⁻¹ • skew x x
def shear (x y : Quat) := (skew x y).1.re

theorem mul_assoc' (x y z : Quat) : mul x (mul y z) = mul (mul x y) z := by
  ext1 <;> simp [mul] <;> ring

theorem mul_add_left (x y z : Quat) : mul (x+y) z = mul x z + mul y z := by
  ext1 <;> simp [mul] <;> ring

theorem mul_add_right (x y z : Quat) : mul x (y+z) = mul x y + mul x z := by
  ext1 <;> simp [mul] <;> ring

theorem smul_mul (a : ℂ) (x y : Quat) : mul (a • x) y = a • mul x y := by
  ext1 <;> simp [mul] <;> ring

theorem mul_smul_left (a : ℝ) (x y : Quat) : mul (a • x) y = a • mul x y := by
  ext1 <;> simp [mul,Complex.real_smul] <;> ring

theorem mul_smul_right (a : ℝ) (x y : Quat) : mul x (a • y) = a • mul x y := by
  ext1 <;> simp [mul,Complex.real_smul] <;> ring

theorem adj_add (x y : Quat) : adj (x+y) = adj x + adj y := by
  ext1 <;> simp [adj,add_comm]

theorem adj_smul (t : ℝ) (x : Quat) : adj (t • x) = t • adj x := by
  ext1 <;> simp [adj,Complex.real_smul]

theorem skew_mul (x y z : Quat) : skew x (mul y z) = mul (skew x y) z := by
  rw [skew,skew,← smul_mul,mul_assoc']

theorem skew_add_left (x y z : Quat) : skew (x+y) z = skew x z + skew y z := by
  rw [skew,skew,skew,adj_add,mul_add_left]

theorem skew_add_right (x y z : Quat) : skew x (y+z) = skew x y + skew x z := by
  rw [skew,skew,skew,smul_add,mul_add_right]

theorem skew_smul_left (t : ℝ) (x y : Quat) : skew (t • x) y = t • skew x y := by
  rw [skew,skew,adj_smul,mul_smul_left]

theorem skew_smul_right (t : ℝ) (x y : Quat) : skew x (t • y) = t • skew x y := by
  rw [skew,skew,smul_comm Complex.I t,mul_smul_right]

theorem skew_flip (x y : Quat) : skew y x = -adj (skew x y) := by
  ext1 <;> simp [skew,adj,mul] <;> ring

theorem center_shear (x y : Quat) : center (shear x y) =
    (2:ℝ)⁻¹ • (skew x y - skew y x) := by
  rw [skew_flip x y,sub_neg_eq_add]
  unfold shear
  generalize skew x y = a
  apply Prod.ext
  · apply Complex.ext <;> simp [center,adj]; ring
  · simp [center,adj]

theorem center_add (s t : ℝ) : center (s+t) = center s + center t := by
  ext1 <;> simp [center]

theorem upper_add (x y : Quat) (z w : ℝ) :
    upper (x+y) (z+shear x y+w) = upper x z + upper y w + skew x y := by
  rw [upper,upper,upper,center_add,center_add,center_shear,skew_add_left,
    skew_add_right,skew_add_right]
  module

theorem upper_smul (a : ℝ) (x : Quat) (z : ℝ) :
    upper (a • x) (a^2*z) = a^2 • upper x z := by
  have h : center (a^2*z) = a^2 • center z := by
    ext1 <;> simp [center,Complex.real_smul]
  rw [upper,upper,h,skew_smul_left,skew_smul_right,smul_smul a a,← sq,
    smul_comm _ (a^2),smul_add]

theorem continuous_shear : Continuous (Function.uncurry shear) := by
  unfold Function.uncurry shear skew adj mul
  fun_prop

theorem adj_mul (x y : Quat) : adj (mul x y) = mul (adj y) (adj x) := by
  ext1 <;> simp [mul,adj] <;> ring

theorem skew_left_mul (x y z : Quat) : skew (mul x y) z = mul (adj y) (skew x z) := by
  rw [skew,adj_mul,skew,mul_assoc']

theorem adj_skew (x y : Quat) : adj (skew x y) = -skew y x := by
  rw [skew_flip x y,neg_neg]

theorem adj_upper (x : Quat) (z : ℝ) : adj (upper x z) + skew x x = upper x z := by
  have h : adj (center z) = center z := by ext1 <;> simp [center,adj]
  rw [upper,adj_add,h,adj_smul,adj_skew]
  module

theorem mul_neg_left (x y : Quat) : mul (-x) y = -mul x y := by
  simpa using mul_smul_left (-1) x y

end BMSZ.Analysis.Principal.Model.Witt
