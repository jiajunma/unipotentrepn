import CombUnipotent.Theory.WavefrontGermUniform

/-! # Control of a localized character by its locally integrable density -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

/-- Local integrability of the Harish-Chandra character on a fixed
compact window. The density may be extended by zero off that window. -/
def Regular (X : CharacterSpace L) (π : Action L) (S : Set L) : Prop :=
  ∃ (_ : MeasurableSpace L) (μ : Measure L) (θ : L → ℂ), Integrable θ μ ∧
    ∀ f : X.test, Function.support f.val ⊆ S →
      X.trace π f = ∫ l, f.val l * θ l ∂μ

theorem Regular.estimate {X : CharacterSpace L} {π : Action L} {S : Set L}
    (h : Regular X π S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : X.test), Function.support f.val ⊆ S →
      ∀ K : ℝ, (∀ l, ‖f.val l‖ ≤ K) → ‖X.trace π f‖ ≤ K * M := by
  obtain ⟨m,μ,θ,hθ,h⟩ := h
  refine ⟨∫ l, ‖θ l‖ ∂μ,integral_nonneg (fun _ ↦ norm_nonneg _),?_⟩
  intro f hf K hk
  rw [h f hf,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hθ.norm.const_mul K) (Eventually.of_forall fun l ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hk l) (norm_nonneg _)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
