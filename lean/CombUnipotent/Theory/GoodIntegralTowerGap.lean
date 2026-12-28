import CombUnipotent.Theory.GoodIntegralTowerFormula

/-! # The full integral and a measurable truncation on an arbitrary Haar product -/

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

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {f : E → ℂ} {t : E → ℝ}
  {η r : ℝ} {s : Set E}

theorem gap (hf : Integrable f μ) (hη : 0 ≤ η)
    (ht : Integrable (fun x ↦ Real.exp (η * t x) * ‖f x‖) μ)
    (hs : MeasurableSet s) (hr : ∀ x ∉ s, r ≤ t x) :
    ‖(∫ x, f x ∂μ) - ∫ x in s, f x ∂μ‖ ≤
      Real.exp (-η * r) * (∫ x, Real.exp (η * t x) * ‖f x‖ ∂μ) := by
  rw [← integral_add_compl hs hf,add_sub_cancel_left,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  let b := Real.exp (-η * r)
  let F := fun x ↦ b * (Real.exp (η * t x) * ‖f x‖)
  have hi : Integrable F μ := ht.const_mul _
  have hp (x) : 0 ≤ F x :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  refine le_trans (b := ∫ x in sᶜ, F x ∂μ) ?_ (setIntegral_le_integral hi (Eventually.of_forall hp))
  refine setIntegral_mono_on hf.norm.integrableOn hi.integrableOn hs.compl (fun x hx ↦ ?_)
  change ‖f x‖ ≤ Real.exp (-η * r) * (Real.exp (η * t x) * ‖f x‖)
  rw [← mul_assoc,← Real.exp_add]
  refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
  rw [neg_mul]
  linarith [mul_le_mul_of_nonneg_left (hr x hx) hη]

attribute [local instance] ClassicalGroup.σfinite
variable {M : LiftPlan} {xs : DualPart} {p : Paint xs} {x u : (M.rep p).E}
    {F : List ℝ → (M.obj p).G → ℂ} {L : Kernel (M.obj p) xs.length}

/-- The omitted set can be any measurable subset of the tail.
Its shape and the radii at all deeper levels are unrestricted. -/
theorem Joint.error (h : Joint M p x u F L) {θ : ℝ} (hθ : 0 ≤ θ)
    (hd : xs.length * θ < (M.obj p).sig.kind.delta)
    {D : Set (M.obj p).G} (hk : IsCompact D) :
    ∃ B : ℝ, ∀ g ∈ D, ∀ (r : ℝ) (s : Set L.space.H), MeasurableSet s →
      (∀ a ∉ s, r ≤ L.space.height a) →
      ‖coefficient (chain M p) g x u - ∫ a in s, L.K g a ∂L.space.μ‖ ≤
        Real.exp (-((M.obj p).sig.kind.alpha * θ) * r) * B := by
  obtain ⟨U,hU⟩ := h.bounded hθ hd
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn U.continuous.continuousOn
  refine ⟨b,fun g hg r s hs hr ↦ ?_⟩
  rw [← h.value g]
  refine (gap (t := L.space.height) (h.absolute g)
    (mul_nonneg (Kind.alpha_pos _).le hθ) (hU g).1 hs hr).trans ?_
  exact mul_le_mul_of_nonneg_left ((hU g).2.trans ((le_abs_self _).trans (hb g hg)))
    (Real.exp_pos _).le

end BMSZ.Theory.GoodIntegral.TowerBounds
