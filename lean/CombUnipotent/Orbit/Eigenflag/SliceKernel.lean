import CombUnipotent.Orbit.Eigenflag.RecoverSliceCoordinates

/-! # Linear base coordinates and the exact kernel of the slice map -/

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

omit [FiniteDimensional ℂ V] in
/-- Any linear coordinate on the ambient base is represented by
a polynomial, evaluated at arbitrary complex characters. -/
theorem base_linear_exists [Finite τ] (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (l : Dual ℂ (C.g × ℂ)) :
    ∃ p : MvPolynomial τ ℂ, ∀ x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ, x p = l (base_pair b x) := by
  obtain ⟨p,hp,_⟩ := dual_value.linear (a := 0) b (fun _ ↦ rfl) l
  refine ⟨p,fun x ↦ ?_⟩
  have he := hp (base_pair b x)
  rwa [eval_base_pair] at he

omit [FiniteDimensional ℂ V] in
theorem base_scalar_exists [Finite τ] (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) :
    ∃ s : MvPolynomial τ ℂ, ∀ x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ, x s = (base_pair b x).2 :=
  base_linear_exists b (LinearMap.snd ℂ _ _)

omit [FiniteDimensional ℂ V] in
/-- The pullback of an ambient equation vanishes on the slice
exactly when it vanishes on all projected points of that slice. -/
theorem mem_slice_kernel [Finite σ] :
    q ∈ RingHom.ker (algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L)) ↔
      ∀ y u, (y,u) ∈ flag_slice T xs b d L → y q = 0 := by
  change Ideal.Quotient.mk (cone_equations (flag_slice T xs b d L))
    (MvPolynomial.C q) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,mem_cone_equations]
  simp only [cone_eval_C]

end BMSZ.Orbit.Eigenflag
