import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates
import CombUnipotent.Orbit.Eigenflag.AffineDirection

/-! # The forward and inverse coordinate formulas define a linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {U α : Type} [AddCommGroup U] [Module ℂ U]
    (w : U ≃ₗ[ℂ] (α → ℂ)) (e : (U × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ)

/-- The forward and inverse coordinate formulas define a linear equivalence. -/
theorem orbit_chart_coordinates : ∃ e : (U × ℂ) ≃ₗ[ℂ] (Option α → ℂ), ∀ y : U × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1) := by
  let F : (U × ℂ) → (Option α → ℂ) := fun y i => i.elim y.2 (w y.1)
  let G : (Option α → ℂ) → (U × ℂ) := fun f => (w.symm (fun j => f (some j)), f none)
  have hleft : Function.LeftInverse G F := by
    intro y
    apply Prod.ext
    · change w.symm (fun j => F y (some j)) = y.1
      have hfun : (fun j => F y (some j)) = w y.1 := by
        funext j
        rfl
      rw [hfun]
      exact w.symm_apply_apply y.1
    · change F y none = y.2
      rfl
  have hright : Function.RightInverse G F := by
    intro f
    funext i
    cases i with
    | none =>
        rfl
    | some j =>
        change w (w.symm (fun k => f (some k))) j = f (some j)
        exact congrFun (w.apply_symm_apply (fun k => f (some k))) j
  have hadd : ∀ y y' : U × ℂ, F (y + y') = F y + F y' := by
    intro y y'
    funext i
    cases i with
    | none =>
        rfl
    | some j =>
        change w (y.1 + y'.1) j = (w y.1 + w y'.1) j
        exact congrFun (map_add w y.1 y'.1) j
  have hsmul : ∀ (c : ℂ) (y : U × ℂ), F (c • y) = c • F y := by
    intro c y
    funext i
    cases i with
    | none =>
        rfl
    | some j =>
        change w (c • y.1) j = (c • w y.1) j
        exact congrFun (map_smul w c y.1) j
  let E : (U × ℂ) ≃ₗ[ℂ] (Option α → ℂ) :=
    { toFun := F
      invFun := G
      left_inv := hleft
      right_inv := hright
      map_add' := hadd
      map_smul' := hsmul }
  refine ⟨E, ?_⟩
  intro y i
  rfl

end BMSZ.Theory.LeviExtension.Effective
