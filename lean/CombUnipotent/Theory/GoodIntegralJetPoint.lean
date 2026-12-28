import CombUnipotent.Theory.GoodIntegralJetUniform

/-! # Linearity of the scalar right derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Profile

variable {H Λ : Type} [Group H] [TopologicalSpace H] [TopologicalSpace Λ]
  {X K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [CompactSpace K]
  {a : Λ → H → ℂ}

def SmoothValues (f : H → ℂ) : Prop :=
  ∀ ds (d : Axis H) y, HasDerivAt (fun t ↦ jet ds f (y * d.val t)) (jet (d :: ds) f y) 0

theorem Regular.values (h : Regular a) (l : Λ) : SmoothValues (a l) := by
  intro ds d y
  have h₁ : Schwartz.Word (fun x : ℝ × ℝ ↦ fun _ : Unit ↦ y * d.val x.1) :=
    (Schwartz.Word.compact (fun _ ↦ y) continuous_const).mul
      (Schwartz.Word.line d.val d.prop (ContinuousLinearMap.fst ℝ ℝ ℝ))
  obtain ⟨v,hv,he⟩ := h.jets ds h₁ (Schwartz.Word.compact (fun _ ↦ 1) continuous_const)
  have h' := Schwartz.point_deriv hv 0 l ()
  simp only [he,mul_one] at h'
  exact h'.differentiableAt.hasDerivAt

variable {f g : H → ℂ}

theorem jet_sub (hf : SmoothValues f) (hg : SmoothValues g)
    (ds : List (Axis H)) (y : H) :
    jet ds (fun z ↦ f z - g z) y = jet ds f y - jet ds g y := by
  induction ds generalizing y with
  | nil => rfl
  | cons d ds ih =>
    rw [jet]
    simp only [ih]
    exact ((hf ds d y).sub (hg ds d y)).deriv

theorem jet_mul (hf : SmoothValues f) (c : ℂ) (ds : List (Axis H)) (y : H) :
    jet ds (fun z ↦ c * f z) y = c * jet ds f y := by
  induction ds generalizing y with
  | nil => rfl
  | cons d ds ih =>
    rw [jet]
    simp only [ih]
    exact ((hf ds d y).const_mul c).deriv

end Directional.Profile

end BMSZ.Theory.GoodIntegral
