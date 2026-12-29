import CombUnipotent.Orbit.Eigenflag.PlaneNumerator
import CombUnipotent.Orbit.Eigenflag.PluckerPolynomial
import CombUnipotent.Orbit.Eigenflag.IncidenceImage

/-! # Polynomial flags as functions of the base variables -/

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

variable {s : ℂ} {W : Fin k → V} {p : Brackets V k}

omit [FiniteDimensional ℂ V] in
theorem eval_base_pair (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) : aeval (b (base_pair b x)) = x := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [aeval_X,base_pair,b.apply_symm_apply]

theorem operator_polynomial [Finite τ] (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (T : Module.End ℂ V) (n : ℕ) :
    ∃ D, vector_value b 0 (fun y ↦ plane_operator (T + y.1.val) y.2 n) D := by
  have h := vector_value.linear (a := 0) b (fun _ ↦ rfl) (C.g.subtype ∘ₗ LinearMap.fst ℂ _ _)
  have hy := (vector_value.const b 0 T).add h
  have hs := vector_value.linear (a := 0) b (fun _ ↦ rfl) (LinearMap.snd ℂ _ _)
  exact ⟨_,(hy.pow n).mul (hy.add (hs.smul (vector_value.const b 0 (1 : Module.End ℂ V))))⟩

/-- The coordinates of the exterior vector are ordinary polynomials
on the base, before imposing any incidence equations. -/
theorem numerator_polynomial [Finite τ] (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (T : Module.End ℂ V) (n : ℕ) (W : Fin k → V) (l : Dual ℂ (Brackets V k)) :
    ∃ f : MvPolynomial τ ℂ, ∀ x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ,
      x f = l (plane_numerator (T + (base_pair b x).1.val) (base_pair b x).2 n W) := by
  obtain ⟨D,hd⟩ := operator_polynomial b T n
  obtain ⟨q,hq⟩ := plucker_polynomial (fun j ↦ hd.apply (vector_value.const b 0 (W j))) l
  refine ⟨q,fun x ↦ ?_⟩
  have he := hq (base_pair b x)
  rw [eval_base_pair] at he
  exact he

end BMSZ.Orbit.Eigenflag
