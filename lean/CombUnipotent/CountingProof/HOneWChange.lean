import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneDTranslate

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Conjugation in the first projection. -/
theorem changeLeft_inv {b : W} (hb : cs.IsLongest b) (p : W × W) (x : W) :
    (changeLeft b p).1⁻¹ * (b * x) * (changeLeft b p).2 =
      b * (p.1⁻¹ * x * p.2) := by
  change (b * p.1 * b)⁻¹ * (b * x) * p.2 = b * (p.1⁻¹ * x * p.2)
  simp only [mul_inv_rev, hb.inv_eq]
  calc
    _ = (b * p.1⁻¹) * (b * (b * x)) * p.2 := by
      simp only [mul_assoc]
    _ = (b * p.1⁻¹) * x * p.2 := by
      rw [longest_twice cs hb x]
    _ = b * (p.1⁻¹ * x * p.2) := by
      simp only [mul_assoc]

end BMSZ.Counting.Hecke
