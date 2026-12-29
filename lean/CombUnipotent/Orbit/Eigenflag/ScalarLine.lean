import CombUnipotent.Orbit.Eigenflag.EmptyImage
import CombUnipotent.Orbit.Eigenflag.ImageCompletion

/-! # Polynomial restriction and vanishing ideal of the scalar line -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

open MvPolynomial

variable {τ : Type} {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {s : MvPolynomial τ ℂ}

/-- Restrict a polynomial in the centred base coordinates to
the line of the original scalar. -/
def scalar_line (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) :
    MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial Unit ℂ :=
  aeval (fun i ↦ MvPolynomial.C (b (0,1) i) * X ())

omit [FiniteDimensional ℂ V] in
theorem scalar_line_eval (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (u : Unit → ℂ) (f : MvPolynomial τ ℂ) :
    aeval u (scalar_line b f) = aeval (b (0,u ())) f := by
  rw [scalar_line,comp_aeval_apply]
  have ha : ((0,u ()) : C.g × ℂ) = u () • ((0,1) : C.g × ℂ) := by simp
  rw [ha,map_smul]
  congr 2
  funext i
  simp [mul_comm]

omit [FiniteDimensional ℂ V] in
theorem scalar_line_X (hs : ∀ a, aeval (b a) s = a.2) :
    scalar_line b s = X () := by
  apply MvPolynomial.funext
  intro u
  rw [← aeval_eq_eval, scalar_line_eval,hs,aeval_X]

omit [FiniteDimensional ℂ V] in
theorem scalar_line_surjective (hs : ∀ a, aeval (b a) s = a.2) :
    Function.Surjective (scalar_line b) := by
  have h : (scalar_line b).comp (aeval (fun _ : Unit ↦ s)) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    rw [AlgHom.comp_apply,aeval_X,scalar_line_X hs]
    rfl
  exact fun f ↦ ⟨_,DFunLike.congr_fun h f⟩

theorem empty_equations (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (hp : Partition o xs) (h₂ : second xs ≤ 0) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [0])) :
    image_equations T xs 0 b = RingHom.ker (scalar_line b).toRingHom := by
  have him := (empty_image hp h₂ ht hc).2.2
  ext f
  rw [mem_image_equations]
  change _ ↔ scalar_line b f = 0
  constructor
  · intro h
    apply MvPolynomial.funext
    intro u
    rw [← aeval_eq_eval,scalar_line_eval,_root_.map_zero]
    exact h _ ((him _).mpr rfl)
  · intro h y hy
    have ha := (him _).mp hy
    have he := scalar_line_eval b (fun _ ↦ y.2) f
    rw [h,_root_.map_zero] at he
    rw [← Prod.eta y,ha]
    exact he.symm

end BMSZ.Orbit.Eigenflag
