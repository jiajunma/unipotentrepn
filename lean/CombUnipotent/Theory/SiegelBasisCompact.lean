import CombUnipotent.Theory.SiegelBasisForm

/-! # Compact metric in integral weight coordinates -/

noncomputable section

namespace BMSZ.Theory.SiegelBasis
open BMSZ.Theory Analysis
open scoped Classical ComplexConjugate Matrix
open Module SiegelGenerator

variable {m n : ℕ} {b : Bool}
  {i j : Fin m}

abbrev Coord (m : ℕ) := Fin m → ℂ

def bilinear (b : Bool) (m : ℕ) : LinearMap.BilinForm ℂ (Coord m) :=
  LinearMap.mk₂ ℂ (fun x y ↦ 2 * (x ⬝ᵥ matrix b m *ᵥ y))
    (fun x y z ↦ by rw [add_dotProduct,mul_add])
    (fun c x y ↦ by rw [smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_left_comm])
    (fun x y z ↦ by rw [Matrix.mulVec_add,dotProduct_add,mul_add])
    (fun c x y ↦ by rw [Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_left_comm])

theorem value (b : Bool) (x y : Coord m) :
    bilinear b m x y = 2 * (x ⬝ᵥ matrix b m *ᵥ y) := rfl

theorem metric (b : Bool) (x y : Coord m) :
    bilinear b m x (conjugate b m y) = 2 * (x ⬝ᵥ star y) := by
  have he : matrix b m *ᵥ conjugate b m y = star y := by
    ext i
    rw [evaluate,apply,Fin.rev_rev,← mul_assoc,square,one_mul]
    rfl
  rw [value,he]

theorem reality (b : Bool) (x y : Coord m) :
    bilinear b m (conjugate b m x) (conjugate b m y) = conj (bilinear b m x y) := by
  rw [metric,value,map_mul,map_ofNat,dotProduct,dotProduct,map_sum,← Equiv.sum_comp Fin.revPerm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change conjugate b m x i.rev * conj (y i.rev) = _
  rw [apply,Fin.rev_rev,map_mul,evaluate,map_mul,fixed]
  ring

theorem symmetry (h : m = degree b n) (x y : Coord m) :
    bilinear b m y x = SiegelGenerator.sign b * bilinear b m x y := by
  rw [value,value,dotProduct,dotProduct,← Equiv.sum_comp Fin.revPerm,mul_left_comm (SiegelGenerator.sign b)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change y i.rev * (matrix b m *ᵥ x) i.rev = _
  rw [evaluate,Fin.rev_rev,reversed h,evaluate]
  ring

theorem positive (b : Bool) (x : Coord m) (hx : x ≠ 0) :
    0 < (bilinear b m x (conjugate b m x)).re := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  rw [metric,dotProduct,Finset.mul_sum,Complex.re_sum]
  simp only [Pi.star_apply,← starRingEnd_apply,Complex.mul_conj]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply Finset.sum_pos'
  · exact fun _ _ ↦ mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  exact ⟨j,Finset.mem_univ _,mul_pos (by norm_num) (Complex.normSq_pos.mpr hj)⟩

end BMSZ.Theory.SiegelBasis
