import CombUnipotent.Cartans.RealMatrixPacketRegularLocus

/-! # The standard basis from the Langlands cardinality and regular characters -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {I U V : Type} [Finite I] [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ V]

/-- The basal basis supplies the cardinality. Regular character
restrictions prove that the proposed standard vectors form another basis. -/
theorem basis_from_restrictions (b : Basis I ℂ V) (f : I → V) (r : I → ℕ)
    (observe : ℕ → V →ₗ[ℂ] U) (v : I → U) (hv : LinearIndependent ℂ v)
    (low : ∀ i n, r i < n → observe n (f i) = 0)
    (same : ∀ i, observe (r i) (f i) = v i) :
    ∃ B : Basis I ℂ V, ∀ i, B i = f i := by
  let F : V →ₗ[ℂ] V := b.constr ℂ f
  have he (i : I) : F (b i) = f i := b.constr_basis ℂ _ _
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x hx
    have hz := LinearMap.mem_ker.mp hx
    have hn := below_from_restrictions b r (fun n ↦ observe n ∘ₗ F) v hv
      (fun i n h ↦ by rw [LinearMap.comp_apply,he,low i n h])
      (fun i ↦ by rw [LinearMap.comp_apply,he,same i])
      x 0 (fun n _ ↦ by rw [LinearMap.comp_apply,hz,map_zero])
    simpa using hn
  let e : V ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective F ⟨hi,(LinearMap.injective_iff_surjective (f := F)).mp hi⟩
  exact ⟨b.map e, fun i ↦ (b.map_apply e i).trans (he i)⟩

end BMSZ.Counting.Cartans.OrbitTable
