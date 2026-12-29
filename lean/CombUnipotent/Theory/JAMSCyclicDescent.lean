import CombUnipotent.Theory.JAMSCharacterTransport

/-! # Existence and uniqueness on a presented cyclic module -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem onGenerator_transport {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (e : A
    ≃ₐ[ℂ] B) (I : Submodule A A) (J : Submodule B B) (h : ∀ a, a ∈ I ↔ e a ∈ J) (χ :
    Subalgebra.center ℂ B →ₐ[ℂ] ℂ) :
    onGenerator I (pullCharacter e χ) ↔ onGenerator J χ := by
  constructor
  · intro hI
    have h' : ∀ b : B, b ∈ J ↔ e.symm b ∈ I := by
      intro b
      simpa using (h (e.symm b)).symm
    have hout := onGenerator_pull e.symm J I h' (pullCharacter e χ) hI
    have hpull : pullCharacter e.symm (pullCharacter e χ) = χ := by
      simpa using (pullCharacter_symm e.symm χ)
    rwa [hpull] at hout
  · exact onGenerator_pull e I J h χ

theorem onGenerator_unique {A : Type} [Ring A] [Algebra ℂ A] {I : Submodule A A} (hi : I ≠ ⊤) {χ ψ
    : Subalgebra.center ℂ A →ₐ[ℂ] ℂ} (hχ : onGenerator I χ) (hψ : onGenerator I ψ) :
    χ = ψ := by
  apply AlgHom.ext
  intro z
  apply sub_eq_zero.mp
  have hmem : (0 : A) - algebraMap ℂ A (χ z - ψ z) ∈ I := by
    have heq : (0 : A) - algebraMap ℂ A (χ z - ψ z) =
        (z.val - algebraMap ℂ A (χ z)) - (z.val - algebraMap ℂ A (ψ z)) := by
      rw [map_sub]
      abel
    rw [heq]
    exact I.sub_mem (hχ z) (hψ z)
  exact (verma_scalar_zero I (proper_relations I hi) 0 (χ z - ψ z) hmem).mp I.zero_mem

theorem onGenerator_exists_unique {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (e : A
    ≃ₐ[ℂ] B) (I : Submodule A A) (J : Submodule B B) (h : ∀ a, a ∈ I ↔ e a ∈ J) (hc : ∃! χ,
    onGenerator J χ) :
    ∃! χ, onGenerator I χ := by
  obtain ⟨χ, hχ, hχuniq⟩ := hc
  refine ⟨pullCharacter e χ, onGenerator_pull e I J h χ hχ, ?_⟩
  intro ψ hψ
  have hψ' : onGenerator J (pullCharacter e.symm ψ) :=
    onGenerator_pull e.symm J I (fun b => by simpa using (h (e.symm b)).symm) ψ hψ
  have heq : pullCharacter e.symm ψ = χ := hχuniq _ hψ'
  calc
    ψ = pullCharacter e (pullCharacter e.symm ψ) := (pullCharacter_symm e ψ).symm
    _ = pullCharacter e χ := by rw [heq]

end BMSZ.Theory.Paper.JAMS.Family
