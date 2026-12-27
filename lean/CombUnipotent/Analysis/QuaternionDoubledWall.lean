import CombUnipotent.Analysis.QuaternionDoubledSharp
import CombUnipotent.Analysis.PrincipalWall

/-! # Proof of the sharp ambient obstruction using only one upper ray -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

open BMSZ.Analysis.Positive.Rallis QuaternionicBoundary
open QuotientDual
def Lower (f : Coord 2 → ℝ) : Prop :=
  ∀ x, exp (-Analysis.rho (2/2) 4 5 x) ≤ f x

def Upper (f : Coord 2 → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    f (Principal.wall t) ≤ C * (1+t)^3 * exp (-5*t)

def refWeight (k : ℕ) (x : Coord 2) := poly k x * exp (-Analysis.rho (2/2) 4 5 x)

def refHC (k : ℕ) : HC (2/2) 4 5 (refWeight k) where
  pos x := by have := mass_nonneg x; unfold refWeight poly; positivity
  C := 1
  hC := one_pos
  k := k
  upper x := by simp [refWeight]
  lower x := by
    rw [one_mul,refWeight]
    exact le_mul_of_one_le_left (exp_pos _).le
      (one_le_pow₀ (by linarith [mass_nonneg x] : 1 ≤ 1 + mass x))

theorem embedded_wall (h : Ostar) :
    QMat.embedded h = Principal.wall (QMat.orth.radial h) := by
  funext i
  fin_cases i <;> rfl

variable {Ξ : Coord 2 → ℝ}

theorem Lower.pos (h : Lower Ξ) (x) : 0 < Ξ x := (exp_pos _).trans_le (h x)

theorem Lower.control (h : Lower Ξ) {V : Coord 2 → ℝ} {η : ℝ}
    (hv : IsBounded 2 η (refWeight 0) V) : IsBounded 2 η Ξ V := by
  obtain ⟨C,k,hC,hv⟩ := hv
  refine ⟨C,k,hC,fun t ↦ (hv t).trans ?_⟩
  have hp := invariantPoly_pos k t
  have hq := rpow_pos_of_pos (psi_pos 2 t) η
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [refWeight,poly] using h t

theorem Upper.control (h : Upper Ξ) {V : Coord 2 → ℝ} {η : ℝ}
    (hv : IsBounded 2 η Ξ V) :
    ∃ W : Coord 2 → ℝ, IsBounded 2 η (refWeight 3) W ∧
      (∀ x, 0 ≤ W x) ∧ ∀ y, V (QMat.embedded y) ≤ W (QMat.embedded y) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨C,k,hC,hv⟩ := hv
  let W (t : Coord 2) := C*A * invariantPoly k t * psi 2 t ^ η * refWeight 3 t
  have hw (x) : 0 ≤ W x := by
    have := (refHC 3).pos x
    have := invariantPoly_pos k x
    have := rpow_pos_of_pos (psi_pos 2 x) η
    unfold W
    positivity
  refine ⟨W,⟨C*A,k,mul_pos hC hA,fun _ ↦ le_rfl⟩,hw,fun y ↦ ?_⟩
  let t := QMat.embedded y
  have he : Ξ t ≤ A * refWeight 3 t := by
    have hn := QMat.orth.radial_nonneg y
    simpa only [t,embedded_wall,refWeight,poly,Analysis.rho,Principal.wall_mass,
      Principal.wall_moment,abs_of_nonneg hn,show (2:ℝ)/2 = 1 by norm_num,
      one_mul,mul_zero,sub_zero,neg_mul,mul_assoc] using ha _ hn
  have hp := rpow_pos_of_pos (psi_pos 2 t) η
  refine ((hv t).trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg hC.le (invariantPoly_pos k _).le) hp.le))).trans_eq ?_
  change _ = W t
  unfold W
  ring


end BMSZ.Analysis.Principal.Model.Doubled
