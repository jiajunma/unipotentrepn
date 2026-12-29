import CombUnipotent.Theory.JAMSCyclicCharacter

/-! # Pullback and uniqueness of a central scalar on the cyclic vector -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem pullCharacter_symm {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ]
    B) (χ : Subalgebra.center ℂ A →ₐ[ℂ] ℂ) :
    pullCharacter e (pullCharacter e.symm χ) = χ := by
  apply AlgHom.ext
  intro z
  change χ ((Subalgebra.centerCongr e).symm (Subalgebra.centerCongr e z)) = χ z
  rw [AlgEquiv.symm_apply_apply]

theorem pullCharacter_injective {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (e : A
    ≃ₐ[ℂ] B) :
    Function.Injective (pullCharacter e) := by
  intro χ ψ h
  apply AlgHom.ext
  intro z
  obtain ⟨w, hw⟩ := (Subalgebra.centerCongr e).toEquiv.surjective z
  rw [← hw]
  exact DFunLike.congr_fun h w

theorem onGenerator_pull {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B)
    (I : Submodule A A) (J : Submodule B B) (h : ∀ a, a ∈ I ↔ e a ∈ J) (χ : Subalgebra.center ℂ B
    →ₐ[ℂ] ℂ) (hχ : onGenerator J χ) :
    onGenerator I (pullCharacter e χ) := by
  intro z
  refine (h (z.val - algebraMap ℂ A (pullCharacter e χ z))).mpr ?_
  rw [span_image_generator]
  exact hχ (Subalgebra.centerCongr e z)

theorem onGenerator_zero {A : Type} [Ring A] [Algebra ℂ A] {I : Submodule A A} (hi : I ≠ ⊤) {χ :
    Subalgebra.center ℂ A →ₐ[ℂ] ℂ} (hχ : onGenerator I χ) (z : Subalgebra.center ℂ A) :
    z.val ∈ I ↔ χ z = 0 := by
  exact verma_scalar_zero I (proper_relations I hi) z.val (χ z) (hχ z)

theorem proper_transport {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B)
    (I : Submodule A A) (J : Submodule B B) (h : ∀ a, a ∈ I ↔ e a ∈ J) (hj : J ≠ ⊤) :
    I ≠ ⊤ := by
  intro hI
  apply proper_relations J hj
  have h1 : (1 : A) ∈ I := by
    rw [hI]
    exact Submodule.mem_top
  have h2 : e (1 : A) ∈ J := (h (1 : A)).mp h1
  simpa using h2

end BMSZ.Theory.Paper.JAMS.Family
