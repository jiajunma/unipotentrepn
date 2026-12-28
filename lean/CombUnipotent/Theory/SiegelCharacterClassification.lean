import CombUnipotent.Theory.SiegelCharacterOrientation

/-! # Classification of ordinary finite characters on the actual real Siegel parabolic -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open ClassicalSpace Siegel Siegel.Datum ContinuousLinearMap

variable {U I P V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {D : Datum I U} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  [AddCommGroup V] [Module ℂ V] (E : D.Paper V)

open Module Matrix

/-- The basis-free orientation is the pullback of the real sign determinant. -/
theorem real_block (hJ : E.s = 1) :
    ∃ A : centralizing E.J ≃* GL (Fin (finrank ℂ V)) ℝ,
      ∀ p, orientation S E p = GLUnitary.signDet _ (A (block S E p)) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective E.e.toLinearMap E.e.injective
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨A,hA⟩ := coordinates (J := E.J) (by
    intro v
    rw [E.square,hJ,one_smul]
    exact (one_smul ℂ v).symm)
  refine ⟨A,fun p ↦ ?_⟩
  rw [GLUnitary.signDet_apply]
  exact orientation_det S E (hA (block S E p))

theorem ordinary_cases (hJ : E.s = 1) {χ : P →* ℂ} (hk : ∀ t, S.T t = 1 → χ t = 1)
    (hq : ∀ t, χ t ^ 4 = 1) : χ = 1 ∨ χ = orientation S E := by
  obtain ⟨A,hA⟩ := real_block S E hJ
  obtain ⟨ρ,rfl⟩ := factor S E hk
  let ψ := ρ.comp A.symm.toMonoidHom
  have h (p : P) : ψ (A (block S E p)) = ρ (block S E p) := by simp [ψ]
  have hh (x) : ψ x ^ 4 = 1 := by
    obtain ⟨u,rfl⟩ := A.surjective x
    obtain ⟨p,rfl⟩ := block_onto S E u
    rw [h]
    exact hq p
  rcases real_cases hh with he | he
  · left
    exact MonoidHom.ext (fun p ↦ (h p).symm.trans (DFunLike.congr_fun he _))
  · right
    exact MonoidHom.ext (fun p ↦ (h p).symm.trans ((DFunLike.congr_fun he _).trans (hA _).symm))

theorem negative (hJ : E.s = 1) (hv : 0 < finrank ℂ V) :
    ∃ p, orientation S E p = -1 := by
  obtain ⟨A,hA⟩ := real_block S E hJ
  let i : Fin (finrank ℂ V) := ⟨0,hv⟩
  obtain ⟨u,hu⟩ := A.surjective (axis i (-1))
  obtain ⟨p,rfl⟩ := block_onto S E u
  exact ⟨p,by rw [hA,hu,sign_axis]⟩

end BMSZ.Theory.SiegelCharacter
