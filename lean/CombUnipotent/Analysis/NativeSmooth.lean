import CombUnipotent.Analysis.NativePhase
import CombUnipotent.Analysis.NativeQuotient
import CombUnipotent.Analysis.SymplecticFullAverages
import CombUnipotent.Analysis.SymplecticGrowthLift

/-! # Smoothness and uniform moderate growth before finite length -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open MeasureTheory Symplectic RadialGrowth QuotientDual
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable polynormable_quotient first_quotient

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] (π : A.G →* (E →L[ℂ] E))

/-- The bound is uniform over the whole quotient, for each continuous
seminorm. The exponent is allowed to depend on that seminorm. -/
theorem uniform_full : Uniform (weight S.native.coord) (full P.ω π) := by
  let N := differences P.ω π
  let q := N.mkQL
  have h := (oscillator P.model P.dual).right_tensor (fun _ ↦ Real.exp_pos _) E
  intro r hr
  obtain ⟨n, u, hu, h₀⟩ := h (r.comp q.toLinearMap) (hr.comp q.continuous)
  refine ⟨n, TensorQuotient.push q.toLinearMap N.mkQ_surjective u,
    TensorQuotient.continuous_push q N.mkQ_surjective N.isOpenMap_mkQ hu, fun g y ↦ ?_⟩
  rw [mul_comm]
  apply Projective.le_mul_push q N.mkQ_surjective u (pow_nonneg
    (zero_le_one.trans (weight_one S.native.coord g)) _)
  rintro x rfl
  rw [mul_comm]
  exact h₀ g x

/-- The target acts smoothly even when no length or irreducibility
assumption is imposed on the source. -/
theorem full_smooth [FirstCountableTopology E] : SmoothModerate S (full P.ω π) := by
  let N := differences P.ω π
  refine ⟨polynormable_quotient N, StarExact.full_t2 _, first_quotient N,
    QuotientAddGroup.completeSpace_right _ N.toAddSubgroup, full_strong π P.ω continuous_id,
    ?_, P.uniform_full π⟩
  intro p hp y L
  obtain ⟨x, rfl⟩ := N.mkQ_surjective y
  exact (P.oscillator_smooth p hp).tensor (E := E) x (L.comp N.mkQL)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
