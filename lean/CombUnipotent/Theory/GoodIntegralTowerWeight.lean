import CombUnipotent.Theory.GoodIntegralTowerKernel

/-! # The scalar origin and factorization of every exponential moment -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

attribute [local instance] ClassicalGroup.σfinite

namespace Kernel

variable {S A : Stage} {n m : ℕ} {X : Smooth A}

theorem initial_bounded (b : Witness X) (x u : X.E) (θ : ℝ) :
    (initial X b x u).Bounded θ := by
  obtain ⟨U,p,q,_,_,h,bnd⟩ := GoodIntegral.growth b
  obtain ⟨W,hw,hp,hle,ow⟩ :=
    ActualExtension.regularize (Data.mult_pos A.sig.kind).le A.native.hc h
  let V : Radial A (A.order - (0:ℕ) * θ) := ⟨W,hw,hp,by simpa using ow⟩
  have hq : 0 ≤ p u * q x := mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  refine ⟨V.scale (p u * q x + 1) (add_pos_of_nonneg_of_pos hq one_pos),fun a ↦ ?_⟩
  constructor
  · change Integrable (fun _ : Unit ↦ Real.exp (A.sig.kind.alpha * θ * 0) *
      ‖coefficient b a x u‖) (Measure.dirac ())
    exact integrable_dirac (by simp)
  change (∫ _ : Unit, Real.exp (A.sig.kind.alpha * θ * 0) *
      ‖coefficient b a x u‖ ∂Measure.dirac ()) ≤ (p u * q x + 1) * W (A.native.coord a)
  rw [integral_dirac,mul_zero,Real.exp_zero,one_mul]
  exact (bnd a x u).trans ((mul_le_mul_of_nonneg_left (hle _) hq).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hp _).le))

variable (T : Theta S X m) (y v : Model T.l) (L : Kernel A n)

def multiplier (θ : ℝ) (h : S.G) (g : A.G) :=
  ‖osc T y v h g‖ * Real.exp (A.sig.kind.alpha * θ * radius A.toClassicalGroup g)

theorem multiplier_nonneg (θ : ℝ) (h : S.G) (g : A.G) :
    0 ≤ multiplier T y v θ h g := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem next_moment (θ : ℝ) (h : S.G) (g : A.G) (a : L.space.H) :
    (L.next T y v).moment θ h (g,a) =
      multiplier T y v θ h g * L.moment θ g a := by
  change Real.exp (S.sig.kind.alpha * θ *
      (radius A.toClassicalGroup g + L.space.height a)) *
    ‖row T y v h g * L.K g a‖ = _
  have ha : S.sig.kind.alpha = A.sig.kind.alpha := by
    rw [Kind.alpha,Kind.alpha,dual_mult T.descent]
  rw [ha,mul_add,Real.exp_add,norm_mul,row_norm]
  unfold multiplier moment
  ring

end Kernel

end BMSZ.Theory.GoodIntegral.TowerBounds
