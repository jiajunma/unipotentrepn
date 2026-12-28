import CombUnipotent.Theory.GoodIntegralOscillatorBilinear

/-! # Smoothing on one unitary representation and the opposite bilinear pairing -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open RootDensity ActualMargins ClassicalSpace CompactFrame

namespace Opposite

variable {S T R : ClassicalGroup} {l m : ℕ}

namespace Pair

variable {V W G : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  (E : V ≃L⋆[ℂ] W) {a : G →* (V →L[ℂ] V)} {b : G →* (W →L[ℂ] W)}
  {H : Positive.Form W} (hb : UnitaryForm (fun g ↦ b g) H)
  (he : ∀ g x, E (a g x) = b g (E x))

include hb he in
theorem flipped : Paired (fun g ↦ b g) (fun g ↦ a g) (form E H).flip := by
  have hp := dual E hb he
  refine ⟨hp.continuous.comp continuous_swap,hp.right,hp.left,?_⟩
  intro g x y
  exact ((hp.adjoint g⁻¹ y x).trans (by rw [inv_inv]; rfl)).symm

variable [MeasurableSpace G] (μ : Measure G) (test : Set (G → ℂ))

/-- Smooth representability on a single unitary globalization. -/
def Regular (b : G →* (W →L[ℂ] W)) (H : Positive.Form W) : Prop :=
  ∀ f ∈ test, ∀ L : W →L[ℂ] ℂ, ∃ u, ∀ x, H u x = ∫ g, f g * L (b g⁻¹ x) ∂μ

omit [IsTopologicalAddGroup V] in
theorem smoothing_iff :
    Smoothing μ test (fun g ↦ b g) (form E H) ↔ Regular μ test b H := by
  constructor
  · intro h f hf L
    obtain ⟨v,hv⟩ := h f hf L
    exact ⟨E v,hv⟩
  intro h f hf L
  obtain ⟨u,hu⟩ := h f hf L
  obtain ⟨v,rfl⟩ := E.surjective u
  exact ⟨v,hu⟩

end Pair
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
