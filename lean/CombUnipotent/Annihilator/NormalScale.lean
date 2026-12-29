import CombUnipotent.Annihilator.RealWall

/-! # Scaling identities for normalized affine tests
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.RealWall
open scoped Classical

theorem normal_change (a b x y m : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
  y / b - (y - m*x) / b = (1 - (b - m*a) / b) * (x / a) :=
  by field_simp [ha, hb] <;> ring

theorem normal_transport (a b x u : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
  (u*x) / b = ((u*a) / b) * (x / a) := by
  field_simp [ha, hb] <;> ring

theorem normal_product (a b m n : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hm : 2 / a = m / b) (hn : n / a = 2 / b) :
  m * n = 4 := by
  have hm' : 2 * b = m * a := (div_eq_div_iff ha hb).mp hm
  have hn' : n * b = 2 * a := (div_eq_div_iff ha hb).mp hn
  apply mul_right_cancel₀ (mul_ne_zero ha hb)
  calc
    m * n * (a * b) = (m * a) * (n * b) := by ring
    _ = (2 * b) * (2 * a) := by rw [← hm', hn']
    _ = 4 * (a * b) := by ring

end BMSZ.Counting.Continuation.AV.RealWall
