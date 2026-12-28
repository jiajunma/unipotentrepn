import CombUnipotent.Theory.SiegelCharacterLevi

/-! # Real coordinates and the determinant on the complex induction plane -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open ClassicalSpace Matrix MixedParameter MixedParameter.Scalar Orbit Module

variable {ι V : Type} [DecidableEq ι] [Fintype ι] [AddCommGroup V] [Module ℂ V]
  {J : V →ₗ⋆[ℂ] V} (e : V ≃ₗ[ℂ] (ι → ℂ)) (h : Intertwines J (space _ realJ) e.toLinearMap)

include h in
theorem real_det (g : centralizing J) :
    g.val.toLinearMap.det = ((real.toGL e h g).val.det : ℂ) := by
  let Y := (Complex.ofRealHom.mapMatrix (real.toGL e h g).val)
  have he : e.toLinearMap.comp (g.val.toLinearMap.comp e.symm.toLinearMap) = Y.mulVecLin := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    funext i
    change e (g.val (e.symm (e x))) i = _
    rw [e.symm_apply_apply,real.toGL_apply e h]
    rfl
  change _ = Complex.ofRealHom (real.toGL e h g).val.det
  rw [← LinearMap.det_conj _ e,he,← LinearMap.det_toMatrix',Matrix.toMatrix'_mulVecLin,
    RingHom.map_det]

/-- The field is determined by the square of the real structure. -/
theorem coordinates [FiniteDimensional ℂ V] (hJ : JSquare false J) :
    ∃ A : centralizing J ≃* GL (Fin (finrank ℂ V)) ℝ,
      ∀ g, g.val.toLinearMap.det = ((A g).val.det : ℂ) := by
  obtain ⟨e,he⟩ := hJ.equiv (Scalar.square (ι := Fin (finrank ℂ V)) real_square)
    (by rw [finrank_pi,Fintype.card_fin])
  exact ⟨real.toGL e he, real_det e he⟩

end BMSZ.Theory.SiegelCharacter
