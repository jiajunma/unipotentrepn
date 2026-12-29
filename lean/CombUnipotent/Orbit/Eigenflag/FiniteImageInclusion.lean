import CombUnipotent.Orbit.Eigenflag.ProjectedRestriction
import CombUnipotent.Orbit.Eigenflag.FiniteTopChart

/-! # Finite inclusion and isomorphism on the noncentral open -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {L : Fin k → Dual ℂ V} {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}

variable {r s q : MvPolynomial τ ℂ}

/-- The uncompleted finite inclusion of G5.3 at the actual top
matrix. The same pullback becomes bijective over the nonzero
parameter. Both base and slice use their geometric vanishing ideals. -/
theorem finite_image_inclusion [Finite σ] [Finite τ]
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (hp : Partition o xs) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k])) :
    ∃ (L : Fin k → Dual ℂ V) (r s : MvPolynomial τ ℂ),
      aeval (b 0) r = 1 ∧ separates_over T xs b L r ∧
      (∀ x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ, x s = (base_pair b x).2) ∧
      (open_pullback T xs b d L r).toRingHom.Finite ∧
      Function.Injective (open_pullback T xs b d L r) ∧
      bijective_over (open_pullback T xs b d L r).toRingHom (projected_class T xs k b r s) := by
  obtain ⟨L,r,hr,hf,ho⟩ := finite_top_chart b d hp h₂ he ht hc
  obtain ⟨s,hs⟩ := base_scalar_exists b
  have h : separates_over T xs b L r := fun x hx ↦ (ho x hx).1
  exact ⟨L,r,s,hr,h,hs,projected_restriction ht h hf hs⟩

end BMSZ.Orbit.Eigenflag
