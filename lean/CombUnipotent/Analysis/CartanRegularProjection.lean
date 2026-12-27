import CombUnipotent.Analysis.CartanRegularRank

/-!
# Orthogonal projections onto the chosen real or quaternionic rows
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Regular
open RootDensity ClassicalSpace Module Conjugacy
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

def invMass : ℝ := if C.ε * C.d = 1 then 4⁻¹ else 2⁻¹

def proj (x : V) : End ℂ V :=
  (invMass C : ℂ) • (line C x x + line C (C.J x) (C.J x))

theorem proj_apply (x y : V) :
    proj C x y = (invMass C : ℂ) • (C.h y x • x + C.h y (C.J x) • C.J x) := rfl

theorem line_sym (x : V) : Symmetric C (line C x x) := by
  intro v w
  rw [line_apply,line_apply,hsmul,hsmul',C.h_conj,mul_comm]

theorem proj_sym (x : V) : Symmetric C (proj C x) := by
  intro v w
  simp only [proj,LinearMap.smul_apply,LinearMap.add_apply,hsmul,hsmul',hadd,hadd',
    line_sym C x v w,line_sym C (C.J x) v w,Complex.conj_ofReal]

theorem proj_J (x y : V) : proj C x (C.J y) = C.J (proj C x y) := by
  have h : line C (C.J (C.J x)) (C.J (C.J x)) = line C x x := by
    rw [C.J_sq]
    rcases C.d_cases with hd|hd <;> rcases C.ε_cases with he|he <;> simp [he,hd,line_neg]
  have hh (u : V) : line C (C.J u) (C.J u) (C.J y) = C.J (line C u u y) := by
    rw [line_apply,line_apply,map_smulₛₗ,hJ]
  simp only [proj,LinearMap.smul_apply,LinearMap.add_apply,map_smulₛₗ,map_add,
    Complex.conj_ofReal,← hh,h,add_comm]

theorem proj_L (x y : V) : proj C (C.L x) (C.L y) = C.L (proj C x y) := by
  rw [proj_apply,proj_apply,map_smul,map_add,map_smul,map_smul,C.comm,hL,hL]

theorem proj_L' (x y : V) : proj C x (C.L y) = C.L (proj C (C.L x) y) := by
  have h : proj C (C.L (C.L x)) = proj C x := by
    rw [C.L_sq]
    rcases C.d_cases with h|h <;> simp [proj,h,line_neg]
  conv_lhs => rw [← h]
  exact proj_L C _ _

theorem proj_eigen (p : End ℂ V) (x : V) (r : ℂ)
    (h : p x = r • x) (hj : p (C.J x) = r • C.J x) (v : V) :
    p (proj C x v) = r • proj C x v := by
  rw [proj_apply,map_smul,map_add,map_smul,map_smul,h,hj]
  module

namespace Directions

variable {C} {n : ℕ} (D : Directions C n)

theorem cross (i j : Fin n) : C.h (D.x i) (C.L (C.J (D.x j))) = 0 := by
  by_cases h : C.ε * C.d = 1
  · rw [D.real h,D.null]
  · have h' : C.ε * C.d = -1 := by
      rcases C.d_cases with hd|hd <;> rcases C.ε_cases with he|he <;> simp [he,hd] at h ⊢
    exact (D.skew h' i j).2

theorem proj_same (i j : Fin n) :
    proj C (D.x i) (D.x j) = if i = j then D.x j else 0 := by
  rw [proj_apply,D.orth]
  by_cases h : C.ε * C.d = 1
  · rw [D.real h,D.orth]
    by_cases he : i = j
    · subst i
      simp only [invMass,h,ite_true,Complex.ofReal_inv,Complex.ofReal_ofNat]
      module
    · simp [he,Ne.symm he]
  · have h' : C.ε * C.d = -1 := by
      rcases C.d_cases with hd|hd <;> rcases C.ε_cases with he|he <;> simp [he,hd] at h ⊢
    rw [(D.skew h' j i).1,zero_smul,add_zero]
    by_cases he : i = j
    · subst i
      simp [invMass,h,smul_smul]
    · simp [he,Ne.symm he]

theorem proj_other (i j : Fin n) : proj C (C.L (D.x i)) (D.x j) = 0 := by
  rw [proj_apply,C.comm,D.null,D.cross,zero_smul,zero_smul,zero_add,smul_zero]

theorem ne (i : Fin n) : D.x i ≠ 0 := by
  intro h
  have he := D.orth i i
  rw [h] at he
  norm_num [ClassicalSpace.h] at he

end Directions
end BMSZ.Analysis.Polar.Regular
