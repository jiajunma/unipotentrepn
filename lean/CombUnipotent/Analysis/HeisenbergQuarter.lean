import CombUnipotent.Analysis.HeisenbergFourier

/-! # Fourier covariance with the Weyl action -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Fourier

def quarter (l : ℕ) : Point l ≃* Point l where
  toFun a := ⟨-a.p,a.q,a.z⟩
  invFun a := ⟨a.p,-a.q,a.z⟩
  left_inv a := by simp
  right_inv a := by simp
  map_mul' a b := by
    simp only [Point.mul_def,neg_add,show ∀ x y : Coord l, dot x (-y) = -dot x y by
      intros; simp [dot,Finset.sum_neg_distrib],dot_comm b.q a.p,dot_comm a.q b.p]
    congr 1
    ring

theorem rotate_phase (a : Point l) (x y : Coord l) :
    -dot y x + phase a y = phase (quarter l a) x + -dot (y+√2 • a.q) (x+√2 • (quarter l a).q) := by
  have hn (x y : Coord l) : dot x (-y) = -dot x y := by simp [dot,Finset.sum_neg_distrib]
  change -dot y x + phase a y = phase ⟨-a.p,a.q,a.z⟩ x + -dot (y+√2 • a.q) (x+√2 • -a.p)
  simp only [phase,dot_add,add_dot,dot_smul,smul_dot,hn,dot_comm y a.p,dot_comm a.q a.p]
  linear_combination -(dot a.p a.q) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem cov (a : Point l) (u : Model l) :
    transform l (rho a u) = rho (quarter l a) (transform l u) := by
  ext x
  rw [rho_apply,transform_apply,transform_apply,mul_left_comm (chi _),← integral_const_mul (chi _),
    ← integral_add_right_eq_self
      (fun y ↦ chi (phase (quarter l a) x) * (chi (-dot y (x+√2 • (quarter l a).q)) * u y))
      (√2 • a.q)]
  refine congrArg (factor (freq l) * ·) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [rho_apply,← mul_assoc,← chi_add,rotate_phase,chi_add,mul_assoc]

def liftQuarter (l : ℕ) : Implementer l := ⟨transform l,quarter l,iso,cov⟩

end Fourier

end BMSZ.Analysis.Heisenberg
