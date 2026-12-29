import CombUnipotent.Symmetric.MarkedMonomialClassification
import CombUnipotent.Symmetric.MarkedComplexDiagonal
import CombUnipotent.Symmetric.MarkedIntegralWeight

/-! # The numbered monomial has the transpose-inverse differential of (4.1) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n) (β : Fin n → ℤ)

theorem complexFactor_add (γ : Fin n → ℤ) :
    complexFactor B a (β + γ) = complexFactor B a β * complexFactor B a γ := by
  unfold complexFactor
  rw [map_add, monomial_add]
  rfl

theorem tensorFactor_add {G : Type*} [Group G] (ρ : G →* V ≃ₗ[ℂ] V) (γ : Fin n → ℤ) :
    tensorFactor B ρ a (β + γ) = tensorFactor B ρ a β * tensorFactor B ρ a γ := by
  unfold tensorFactor
  rw [complexFactor_add]
  rfl

theorem complexFactor_path (d : diagonalLie B) (t : ℂ) :
    complexFactor B a β (complexFrame B (complexRay (diagonalEquiv B d) t)) =
      Complex.exp (t * xiDual B a (abstractWeight (fun k ↦ (β k : ℂ))) d) := by
  rw [complexFactor_diag, monomial_path, xi_weight, weight_apply]
  rfl

theorem monomial_differential (d : diagonalLie B) :
    HasDerivAt (fun t : ℂ ↦ complexFactor B a β (complexFrame B (complexRay (diagonalEquiv B d) t)))
      (xiDual B a (abstractWeight (fun k ↦ (β k : ℂ))) d) 0 := by
  simp_rw [complexFactor_path]
  exact complex_exp_deriv _

/-- Every character differentiable on the coordinate exponentials of the
complex diagonal subgroup is attached to a unique abstract lattice point. -/
theorem complexFactor_unique (χ : (diag B).range →* ℂ) :
    RegularAxes (χ.comp (complexFrame B).toMonoidHom) ↔
      ∃! γ : Fin n → ℤ, χ = complexFactor B a γ := by
  rw [monomial_unique]
  constructor
  · rintro ⟨w, hw, huniq⟩
    refine ⟨(arrange a).symm w, ?_, ?_⟩
    · apply MonoidHom.ext
      intro g
      obtain ⟨z, rfl⟩ := (complexFrame B).surjective g
      rw [complexFactor_diag, AddEquiv.apply_symm_apply]
      exact DFunLike.congr_fun hw z
    · intro γ hγ
      apply (arrange a).injective
      rw [AddEquiv.apply_symm_apply]
      apply huniq
      exact MonoidHom.ext fun z ↦ by rw [hγ]; exact complexFactor_diag B a γ z
  · rintro ⟨γ, rfl, _⟩
    have he : (complexFactor B a γ).comp (complexFrame B).toMonoidHom =
        monomial (arrange a γ) := MonoidHom.ext (complexFactor_diag B a γ)
    exact ⟨_, he, fun _ hf ↦ monomial_injective (hf.symm.trans he)⟩

theorem complexFactor_lattice {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (C : Basis (Fin n) ℂ U) (d : diagonalLie C) :
    HasDerivAt (fun t : ℂ ↦ complexFactor C a β (complexFrame C (complexRay (diagonalEquiv C d) t)))
      (integralWeight C a β d) 0 := by
  rw [integralWeight_apply, numberedWeight_eq]
  exact monomial_differential C a β d

end BMSZ.Counting.Symmetric.Marked.Cartan
