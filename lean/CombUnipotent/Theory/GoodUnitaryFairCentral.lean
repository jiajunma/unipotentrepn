import CombUnipotent.Theory.GoodUnitaryFairLevi

/-! # The unit circle detects every integral Levi weight -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Covariant.Signature
open scoped Real

/-- A circle character which is trivial on every point has weight zero. -/
theorem circle {m : ℤ} (h : ∀ z : ℂˣ, Complex.normSq z = 1 → z ^ m = 1) : m = 0 := by
  by_contra hm
  let t : ℝ := π / m
  let z := Complex.exp ((t : ℂ) * Complex.I)
  have hz : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I,one_pow]
  have he := congrArg (fun x : ℂˣ ↦ (x : ℂ)) (h (Units.mk0 z (Complex.exp_ne_zero _)) hz)
  rw [Units.val_zpow_eq_zpow_val,Units.val_one] at he
  change Complex.exp ((t : ℂ) * Complex.I) ^ m = (1 : ℂ) at he
  have ht : (m : ℂ) * (t : ℂ) = (π : ℂ) := by
    unfold t
    push_cast
    exact mul_div_cancel₀ _ (by exact_mod_cast hm)
  rw [← Complex.exp_intCast_mul,← mul_assoc,ht,Complex.exp_pi_mul_I] at he
  norm_num at he

namespace Blocks
variable {pq : Signs} (B : Blocks pq)

/-- Rotate just one block, even when one signature component is zero. -/
def rotation (i : B.Index) (z : ℂˣ) (h : Complex.normSq z = 1) : group (B.tag i) := by
  refine ⟨(Matrix.GeneralLinearGroup.scalar _ z,1),?_,rfl⟩
  intro v w
  apply Finset.sum_congr rfl
  intro k _
  change _ * (Matrix.mulVec (Matrix.diagonal fun _ ↦ z.val) v k) *
    conj (Matrix.mulVec (Matrix.diagonal fun _ ↦ z.val) w k) = _
  rw [Matrix.mulVec_diagonal,Matrix.mulVec_diagonal,map_mul]
  have hz := Complex.mul_conj z.val
  rw [h,Complex.ofReal_one] at hz
  calc
    _ = (z.val * conj z.val) * (Covariant.sign k * v k * conj (w k)) := by ring
    _ = _ := by rw [hz,one_mul]

theorem rotate_det (i : B.Index) (z : ℂˣ) (h : Complex.normSq z = 1) :
    B.detAt i (Pi.mulSingle i (B.rotation i z h)) = z ^ B.d i := by
  change Matrix.GeneralLinearGroup.det ((Pi.mulSingle i (B.rotation i z h) : B.Levi) i).val.1 = _
  rw [Pi.mulSingle_eq_same]
  exact (Matrix.GeneralLinearGroup.det_scalar (n := B.AxisAt i) z).trans (congrArg (z ^ ·) (B.axis_size i))

theorem detect (i : B.Index) (l : B.Index → ℤ) (z : ℂˣ) (h : Complex.normSq z = 1) :
    B.character l (Pi.mulSingle i (B.rotation i z h)) = z ^ ((B.d i : ℤ) * l i) := by
  rw [B.character_apply,Finset.prod_eq_single_of_mem i (Finset.mem_univ _),B.rotate_det,
    zpow_mul,zpow_natCast]
  intro j _ hj
  have hd : B.detAt j (Pi.mulSingle i (B.rotation i z h)) = 1 := by
    change Matrix.GeneralLinearGroup.det
      ((Pi.mulSingle i (B.rotation i z h) : B.Levi) j).val.1 = _
    rw [Pi.mulSingle_eq_of_ne hj]
    exact map_one Matrix.GeneralLinearGroup.det
  rw [hd,one_zpow]

theorem faithful {l m : B.Index → ℤ} (h : ∀ x, B.character l x = B.character m x) : l = m := by
  funext i
  apply mul_left_cancel₀ (show (B.d i : ℤ) ≠ 0 from by exact_mod_cast (B.d_pos i).ne')
  apply sub_eq_zero.mp
  apply circle
  intro z hz
  rw [zpow_sub,← B.detect i l z hz,← B.detect i m z hz,h]
  exact div_eq_one.mpr rfl

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
