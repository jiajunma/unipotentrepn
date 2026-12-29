import CombUnipotent.Analysis.NativePolynomialModel
import CombUnipotent.Analysis.NativePure
import CombUnipotent.Analysis.IntegralFockSmooth

/-! # Transfer of the two trace actions on the completed quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open BMSZ.Analysis.SectionTen.Moment Fock Fock.Schrodinger Fock.Analytic
open BMSZ.ClassicalSpace Module Symplectic Heisenberg

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} (P : SchrödingerPair S A) {ι : Type} [Fintype ι]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (C : Chart S.space A.space α β) {R : Fock.Oscillator S.space A.space β}
  {φ : Pol ι →ₗ[ℂ] Model P.dim}
  (ho : LinearMap.range β = S.space.polarization A.space)
  (hφ : ∀ w p, φ (R.op w p) = op P.model.basis w (φ p))
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}

include ho hφ

theorem transfer_source (D : Differential (A.native.paths P.source.finite) π)
    (u : Coordinate A.V) (p : Pol ι) (x : E) :
    Analytic.pure P.ω π (φ (C.onSource R u p)) x +
      Analytic.pure P.ω π (φ p) (D.act u x) = 0 := by
  have := separating_lift P.ω π
  obtain ⟨hs⟩ := (P.native_axes C R ho).1
  refine derivative_cancel P.ω π (Analytic.pure P.ω π) (continuous_pure P.ω π)
    (source_inv P.ω π) (φ p) x (φ (C.onSource R u p), D.act u x) ?_
  rw [Chart.onSource, Fock.Oscillator.realize_derived hφ]
  exact hs.source D u (φ p) x

theorem transfer_target [PolynormableSpace ℂ E] (π : A.G →* (E →L[ℂ] E)) :
    ∃ D : Differential (S.native.paths P.target.finite) (full P.ω π),
      ∀ u p x, D.act u (Analytic.pure P.ω π (φ p) x) =
        Analytic.pure P.ω π (φ (C.onTarget R u p)) x := by
  have := separating (X := Model P.dim)
  obtain ⟨ht⟩ := (P.native_axes C R ho).2
  have hs := smooth_action ht.diff (by
    intro i s t v
    rw [ht.add, map_mul, mul_apply_eq_comp])
  obtain ⟨B, D, hd⟩ := full_derivatives P.ω π hs
  refine ⟨D, fun u p x ↦ ?_⟩
  have he : B.act u (φ p) = ht.diff.act u (φ p) :=
    B.intertwines_act (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl) ht.diff u (φ p)
  rw [hd, he, ht.act, Chart.onTarget, Fock.Oscillator.realize_derived hφ]
  rfl

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
