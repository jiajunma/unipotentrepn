import CombUnipotent.Theory.GoodIntegralTowerCommon

/-! # Uniform exponential tails on the whole group -/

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

variable {M : LiftPlan} {xs : DualPart} {p : Paint xs} {x u : (M.rep p).E}
    {F : List ℝ → (M.obj p).G → ℂ} {L : Kernel (M.obj p) xs.length}

theorem Joint.envelope (h : Joint M p x u F L) {θ : ℝ} (hθ : 0 ≤ θ)
    (hd : xs.length * θ < (M.obj p).sig.kind.delta) : L.Envelope θ := by
  cases h with
  | initial q x u =>
    let b := (M.seed q).choose_spec.2.choose
    refine ⟨fun _ ↦ ‖b.coord u‖ * ‖conj (b.coord x)‖,?_,?_⟩
    · change Integrable (fun _ : Unit ↦ ‖b.coord u‖ * ‖conj (b.coord x)‖) (Measure.dirac ())
      exact integrable_const _
    intro g a
    change Real.exp (_ * 0) * ‖coefficient (chain M q) g x u‖ ≤ _
    rw [mul_zero,Real.exp_zero,one_mul,scalar,norm_mul,norm_mul,b.character.unit,one_mul]
  | @next ys n q x u y v F L j =>
    refine Kernel.next_envelope _ _ _ _ hθ hd (j.bounded hθ ?_)
    rw [dual_delta (M.next q).descent]
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ ys.length)) hθ).trans_lt hd

theorem Joint.global_error (h : Joint M p x u F L) {θ : ℝ} (hθ : 0 ≤ θ)
    (hd : xs.length * θ < (M.obj p).sig.kind.delta) :
    ∃ B : ℝ, ∀ g (r : ℝ) (s : Set L.space.H), MeasurableSet s →
      (∀ a ∉ s, r ≤ L.space.height a) →
      ‖coefficient (chain M p) g x u - ∫ a in s, L.K g a ∂L.space.μ‖ ≤
        Real.exp (-((M.obj p).sig.kind.alpha * θ) * r) * B := by
  obtain ⟨P,hP,hc⟩ := h.envelope hθ hd
  obtain ⟨_,hU⟩ := h.bounded hθ hd
  refine ⟨∫ a, P a ∂L.space.μ,fun g r s hs hr ↦ ?_⟩
  rw [← h.value g]
  refine (gap (t := L.space.height) (h.absolute g)
    (mul_nonneg (Kind.alpha_pos _).le hθ) (hU g).1 hs hr).trans ?_
  exact mul_le_mul_of_nonneg_left (integral_mono (hU g).1 hP (hc g)) (Real.exp_pos _).le

end BMSZ.Theory.GoodIntegral.TowerBounds
