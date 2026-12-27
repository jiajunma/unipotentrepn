import CombUnipotent.Theory.GoodIntegralMetric

/-! # The matrix coefficient of the actual theta action with both twists -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

variable {S A : Stage} {n : ℕ} {X : Smooth A} {T : Theta S X n}
  {b : Witness X} {I : T.Integral b}

def coefficient (b : Witness X) (g : A.G) (x y : X.E) := metric b x (X.π g y)

abbrev vector (T : Theta S X n) (x : X.E) (y : Model T.l) : T.rep.E :=
  tensorClass T.Ω T.input x y

def integrand (T : Theta S X n) (b : Witness X) (h : S.G)
    (x : X.E) (y : Model T.l) (u : X.E) (v : Model T.l) (g : A.G) :=
  T.before.val g * coefficient b g x u * T.Ω.coeff (h,g) v (bar y)

theorem integrand_eq (h : S.G) (x : X.E) (y : Model T.l) (u : X.E) (v : Model T.l) :
    integrand T b h x y u v = fun g ↦
      coefficients T.input b.pair g u (b.conjugation x) *
        T.Ω.coeff (1,g) ((Symplectic.target T.Ω).act h v) (bar y) := by
  funext g
  change T.before.val g * b.pair (X.π g u) (b.conjugation x) * T.Ω.coeff (h,g) v (bar y) =
    b.pair (T.before.val g • X.π g u) (b.conjugation x) *
      T.Ω.coeff (1,g) (T.Ω.move.left h v) (bar y)
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,← T.Ω.move.first]

theorem action (h : S.G) (u : X.E) (v : Model T.l) :
    T.rep.π h (vector T u v) =
      T.after.val h • vector T u ((Symplectic.target T.Ω).act h v) := by
  rw [vector,vector,class_target]
  rfl

namespace Descends

variable {w : Witness T.rep} (D : Descends I w)
include D

theorem formula (x : X.E) (y : Model T.l) (u : X.E) (v : Model T.l) :
    metric w (vector T x y) (vector T u v) =
      ∫ g, b.pair (T.input g u) (b.conjugation x) * T.Ω.coeff (1,g) v (bar y) ∂A.dg := by
  change metric w (project T (pureTensor x y)) (project T (pureTensor u v)) = _
  rw [D,conjMap_pure,I.matrix.formula]
  rfl

theorem matrix (h : S.G) (x : X.E) (y : Model T.l) (u : X.E) (v : Model T.l) :
    coefficient w h (vector T x y) (vector T u v) =
      T.after.val h * ∫ g, integrand T b h x y u v g ∂A.dg := by
  rw [coefficient,action,map_smul,smul_eq_mul,D.formula,integrand_eq]
  rfl

end Descends

theorem absolute (I : T.Integral b) (h : S.G) (x : X.E) (y : Model T.l) (u : X.E) (v : Model T.l) :
    Integrable (integrand T b h x y u v) A.dg := by
  rw [integrand_eq]
  exact I.matrix.integrable _ _ _ _

end BMSZ.Theory.GoodIntegral
