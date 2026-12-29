import CombUnipotent.AC.PBWImageAction

/-! # The actual identity-symbol equations of a filtered quotient -/

noncomputable section

namespace BMSZ.AC.Saturation.PBWImage
open Module Counting.Continuation AV Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open scoped Classical

variable {R A : Type} [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A]
  (B : Filtered R) (φ : R →ₐ[ℂ] A)

open MvPolynomial

/-- Simultaneous lifts avoid any choice of a polynomial basis for the
coordinates, which need not be linearly independent. -/
theorem polynomial_section (p : Poly B.V) :
    ∃ r : FilteredRing B φ, reduce B φ r = evaluation B φ p ∧
      sectionClass B φ r = p • Image.graded B φ (identity_symbol B) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c • 1,?_,?_⟩
    · rw [map_smul,map_one,show C c = algebraMap ℂ (Poly B.V) c from rfl,
        AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    rw [map_smul,unit_section,(Image.levels B φ).smul_eq,Symbol.scalar]
    rfl
  | add p q hp hq =>
    obtain ⟨r,hr,er⟩ := hp
    obtain ⟨s,hs,es⟩ := hq
    exact ⟨r+s,by rw [map_add,hr,hs,map_add],by rw [map_add,er,es,add_smul]⟩
  | mul_X p a hp =>
    obtain ⟨r,hr,er⟩ := hp
    refine ⟨generator B φ ((coordinates B).choose a) * r,?_,?_⟩
    · rw [map_mul,hr,mul_comm p,map_mul,evaluation_X]
      rfl
    rw [generator_section,er,mul_comm p,mul_smul]

theorem equations (I : TwoSidedIdeal R) (ker : ∀ r, r ∈ I ↔ φ r = 0) (p : Poly B.V) :
    evaluation B φ p = 0 ↔ p • identity_symbol B ∈ graded_ideal B I.asIdeal := by
  obtain ⟨r,hr,er⟩ := polynomial_section B φ p
  rw [← Image.graded_zero_iff B φ I ker,map_smul,← er,section_zero,hr]

end BMSZ.AC.Saturation.PBWImage
