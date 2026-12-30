import CombUnipotent.Orbit.Eigenflag.CompletedPuncturedFibre
import CombUnipotent.Orbit.Eigenflag.GraphTensorEquiv

/-! # The character and multiplicity on a punctured affine chart -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

variable {R A B C K P N : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Field K] [Algebra R K] [Algebra R B] [Algebra A B] [Algebra A C]
    [AddCommGroup P] [Module A P] [AddCommGroup N] [Module A N] [Module C N]
    [IsScalarTower A C N]

/-- Dimension of the fibre of a module along a specified ring character. -/
def puncture_rank (N : Type*) [AddCommGroup N] [Module C N] (ψ : C →+* K) : ℕ :=
  letI := ψ.toAlgebra
  finrank K (K ⊗[C] N)

/-- Restrict a chart character to the affine ring and uniquely extend it
to the punctured ring. The fibre dimension is unchanged. -/
theorem graph_puncture_rank (χ : B →ₐ[R] K) (s : A) (hs : χ (algebraMap A B s) ≠ 0)
    [IsLocalization.Away s C] (f : P →ₗ[A] N)
    [IsLocalizedModule (Submonoid.powers s) f] :
    ∃ ψ : C →+* K, (∀ a : A, ψ (algebraMap A C a) = χ (algebraMap A B a)) ∧
      (∀ ψ' : C →+* K, (∀ a : A, ψ' (algebraMap A C a) = χ (algebraMap A B a)) → ψ' = ψ) ∧
      evaluation_rank (B ⊗[A] P) χ = puncture_rank N ψ := by
  let _ := χ.toRingHom.toAlgebra
  let _ := (χ.toRingHom.comp (algebraMap A B)).toAlgebra
  let _ : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨ψ, hψ, E, _, _, he⟩ := completed_punctured_fibre (K := K) C B s hs f
  refine ⟨ψ, hψ, ?_, he⟩
  intro ψ' hψ'
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  exact RingHom.ext fun a ↦ (hψ' a).trans (hψ a).symm

end BMSZ.Orbit.Eigenflag
