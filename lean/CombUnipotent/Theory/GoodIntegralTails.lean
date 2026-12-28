import CombUnipotent.Theory.GoodIntegralCut

/-! # The row estimate uniformly in the target on compact sets -/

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

theorem tails (I : T.Integral b) {θ : ℝ} (hθ : GoodAbsolute.Admissible S A n θ)
    (hp : 0 ≤ θ) (x u : X.E) (y v : Model T.l) {K : Set S.G} (hk : IsCompact K) :
    ∃ B : ℝ, ∀ h ∈ K, ∀ r : ℝ,
      ‖(∫ g, integrand T b h x y u v g ∂A.dg) - cut A r (integrand T b h x y u v)‖ ≤
        Real.exp (-(A.sig.kind.alpha * θ) * r) * B := by
  obtain ⟨H⟩ := GoodAbsolute.selected T b I θ (by simpa using hθ)
  let a h := pureTensor u ((Symplectic.target T.Ω).act h v)
  let d := pureTensor (b.conjugation x) (bar y)
  have ha : Continuous (fun h ↦ H.c * H.p (a h) * H.q d) :=
    (continuous_const.mul (H.left.comp (target_continuous T u v))).mul continuous_const
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨B,?_⟩
  intro h hh r
  refine (remainder (absolute I h x y u v) r).trans ?_
  rw [actual I]
  refine (H.tail (GoodAbsolute.radius_continuous _).measurable ?_ (a h) d r).trans ?_
  · exact mul_nonneg (Kind.alpha_pos _).le hp
  · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB h hh)) (Real.exp_pos _).le

end BMSZ.Theory.GoodIntegral
