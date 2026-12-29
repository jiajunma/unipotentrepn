import CombUnipotent.Analysis.ThetaScalarHomogeneous

/-!
# A retraction onto the polarized variables

The projection to the minus i eigenspace commutes with both compact
matrix groups. An arbitrary left inverse in polynomial coordinates is
therefore sufficient after projection.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open Moment.Fock BMSZ.ClassicalSpace
open Complex (I)

variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  [FiniteDimensional ℂ W]

theorem polarized_retraction (c : Chart P Q α β)
    (ho : LinearMap.range β = P.polarization Q) :
    ∃ a : (W →ₗ[ℂ] V) →ₗ[ℂ] (ι → ℂ), (∀ z, a (β z) = z) ∧
      ∀ g ∈ P.complexK, ∀ h ∈ Q.complexK, ∀ f,
        β (a (howeAction (g,h) f)) = howeAction (g,h) (β (a f)) := by
  obtain ⟨s,hs⟩ := β.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr c.injective)
  have he (z) : s (β z) = z := DFunLike.congr_fun hs z
  let R := (2 : ℂ)⁻¹ • (LinearMap.id + I • P.homL Q)
  have hr (f) : R f = (2 : ℂ)⁻¹ • (f + I • P.homL Q f) := rfl
  have hm (f) : β (s (R f)) = R f := by
    have h : R f ∈ LinearMap.range β := by
      rw [ho,hr]
      apply (P.polarization Q).smul_mem
      rw [mem_polarization_iff_eigen,map_add,map_smul,homL_sq P Q c.dual,smul_neg,
        neg_smul,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,neg_add,neg_neg,add_comm]
    obtain ⟨z,hz⟩ := h
    rw [← hz,he]
  refine ⟨s.comp R,?_,?_⟩
  · intro z
    have hz := (P.mem_polarization_iff_eigen Q _).mp (c.polarized z)
    rw [LinearMap.comp_apply,hr,hz,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,
      ← two_smul ℂ,inv_smul_smul₀ two_ne_zero,he]
  intro g hg h hh f
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hm,hm,hr,hr,P.homL_howeAction Q hg hh,
    map_smul,map_add,map_smul]

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
