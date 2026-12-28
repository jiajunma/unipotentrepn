import CombUnipotent.Theory.GoodIntegralTowerDomain

/-! # One scalar integrand on the whole product of Haar measures -/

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

/-- A joint integrand with explicit integration variables. -/
structure Kernel (S : Stage) (n : ℕ) where
  space : Domain n
  K : S.G → space.H → ℂ
  meas : Measurable (Function.uncurry K)

variable {S A : Stage} {n m : ℕ} {X : Smooth A}
    (T : Theta S X m) (y v : Model T.l)

def row (h : S.G) (g : A.G) : ℂ :=
  T.after.val h * (T.before.val g * osc T y v h g)

theorem row_norm (h : S.G) (g : A.G) :
    ‖row T y v h g‖ = ‖osc T y v h g‖ := by
  rw [row,norm_mul,norm_mul,T.after.unit,T.before.unit,one_mul,one_mul]

theorem row_meas : Measurable (Function.uncurry (row T y v)) :=
  ((T.after.cont.comp continuous_fst).mul
    ((T.before.cont.comp continuous_snd).mul (T.Ω.coeff_continuous v (bar y)))).measurable

namespace Kernel

def initial (X : Smooth S) (b : Witness X) (x u : X.E) : Kernel S 0 where
  space := Domain.origin
  K h _ := coefficient b h x u
  meas := (coefficient_continuous b x u).measurable.comp measurable_fst

def next (L : Kernel A n) : Kernel S (n+1) where
  space := L.space.extend A
  K h a := row T y v h a.1 * L.K a.1 a.2
  meas := ((row_meas T y v).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (L.meas.comp measurable_snd)

variable (L : Kernel S n)

def moment (θ : ℝ) (h : S.G) (a : L.space.H) :=
  Real.exp (S.sig.kind.alpha * θ * L.space.height a) * ‖L.K h a‖

theorem K_meas (h : S.G) : Measurable (L.K h) :=
  L.meas.comp (measurable_const.prodMk measurable_id)

theorem moment_meas (θ : ℝ) (h : S.G) : Measurable (L.moment θ h) :=
  (Real.measurable_exp.comp (measurable_const.mul L.space.measurable)).mul (L.K_meas h).norm

theorem pos (θ : ℝ) (h : S.G) (a) : 0 ≤ L.moment θ h a :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- The total radial weight consumed is n times the weight per factor. -/
def Bounded (θ : ℝ) : Prop :=
  ∃ U : Radial S (S.order - n * θ),
    ∀ h, Integrable (L.moment θ h) L.space.μ ∧
      (∫ a, L.moment θ h a ∂L.space.μ) ≤ U.onGroup h

end Kernel

end BMSZ.Theory.GoodIntegral.TowerBounds
