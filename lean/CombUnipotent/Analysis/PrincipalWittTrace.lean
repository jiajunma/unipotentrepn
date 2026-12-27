import CombUnipotent.Analysis.PrincipalWittVector

/-! # Quaternionic Frobenius norm from the Witt form alone -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open Real
open QMat (zero_mul mul_zero e_mul adj_e adj_zero)

def second : Space := (0,e,0)

def basis : Fin 3 → Space := ![first e,second,last]

def frobenius (A : Space →ₗ[ℝ] Space) := ∑ i, energy (A (basis i))

theorem size_neg (x : Quat) : size (-x) = size x := by simp [size]

theorem size_I (x : Quat) : size (Complex.I • x) = size x := by simp [size]

theorem form_left (v : Space) : ∑ i, size (form (basis i) v) = energy v := by
  simp [Fin.sum_univ_succ,basis,second,last,first,form,skew,adj_e,adj_zero,zero_mul,e_mul,
    size_I,size_neg,energy]
  ring

theorem form_right (v : Space) : ∑ i, size (form v (basis i)) = energy v := by
  simp [Fin.sum_univ_succ,basis,second,last,first,form,skew,mul_zero,mul_e,
    size_neg,size_mul,size_I,size_adj,size_e,energy]
  ring

theorem frobenius_inverse {A B : Space →ₗ[ℝ] Space}
    (h : ∀ x y, form (A x) y = form x (B y)) : frobenius A = frobenius B := by
  unfold frobenius
  simp_rw [← form_right (A _),h]
  rw [Finset.sum_comm]
  simp_rw [form_left]

theorem skew_real (x : Quat) : (skew x x).1.re = 0 := by
  have h := congrArg (fun a : Quat ↦ a.1.re) (adj_skew x x)
  simp [adj] at h
  linarith

theorem size_upper (x : Quat) (z : ℝ) : size (upper x z) = z^2 + size x ^ 2 / 4 := by
  rw [← size_skew]
  simp only [size,QMat.norm_formula]
  simp [upper,center,skew_real]
  ring

theorem second_image (t : ℝ) (x : Quat) (z : ℝ) :
    diagonal t (n x z second) = (exp t • skew x e,e,0) := by
  simp [second,n,diagonal,mul_zero]

theorem frobenius_diag (A : Space →ₗ[ℝ] Space) (t : ℝ)
    (h : ∀ x, A x = diagonal t x) :
    frobenius A = 3 + Polar.chord t ^ 2 := by
  have he : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have h₀ : diagonal t (first e) = first (exp t • e) := by simp [diagonal,first]
  have h₁ : diagonal t second = second := by simp [diagonal,second]
  have h₂ : diagonal t last = (0,0,exp (-t) • e) := by simp [diagonal,last]
  simp only [frobenius,Fin.sum_univ_succ,basis,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_fin_one,h,h₀,h₁,h₂,energy_first,size_smul,size_e]
  have hz : size 0 = 0 := by simp [size]
  simp [energy,second,size_smul,size_e,hz,Polar.chord]
  nlinarith

end BMSZ.Analysis.Principal.Model.Witt
