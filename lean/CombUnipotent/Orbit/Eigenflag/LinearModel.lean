import CombUnipotent.Orbit.Eigenflag.VectorValue
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Linear coordinates detect projected tangent vectors -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

variable {F : E → V} {G : E → W} {x : V} {y : W}

theorem polynomial_ext {p q : MvPolynomial σ ℂ} (e : E ≃ₗ[ℂ] (σ → ℂ))
    (h : ∀ x, MvPolynomial.aeval (e x) p = MvPolynomial.aeval (e x) q) : p = q := by
  apply MvPolynomial.funext
  intro x
  simpa only [e.apply_symm_apply, MvPolynomial.aeval_eq_eval] using h (e.symm x)

theorem dual_value.unique (h : dual_value e a f t) (k : dual_value e a f u) :
    t = u := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  rw [polynomial_ext e (fun x ↦ (hp x).trans (hq x).symm)]

variable {τ : Type*} {v : V ≃ₗ[ℂ] (τ → ℂ)} {p : E →ₗ[ℂ] V} {w : τ → MvPolynomial σ ℂ}

/-- Coordinate polynomials of a linear map. -/
def linear_model (e : E ≃ₗ[ℂ] (σ → ℂ)) (v : V ≃ₗ[ℂ] (τ → ℂ))
    (p : E →ₗ[ℂ] V) (w : τ → MvPolynomial σ ℂ) : Prop :=
  ∀ i x, MvPolynomial.aeval (e x) (w i) = v (p x) i

theorem linear_model_exists [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (v : V ≃ₗ[ℂ] (τ → ℂ)) (p : E →ₗ[ℂ] V) :
    ∃ w, linear_model e v p w := by
  have h (i : τ) := dual_value.linear (a := 0) e (fun _ ↦ rfl)
    ((LinearMap.proj i) ∘ₗ v.toLinearMap ∘ₗ p)
  unfold dual_value at h
  choose w hw _ using h
  exact ⟨w,hw⟩

theorem linear_model.origin (h : linear_model e v p w) (i : τ) :
    MvPolynomial.aeval (fun _ ↦ (0:ℂ)) (w i) = 0 := by
  change MvPolynomial.aeval (0 : σ → ℂ) (w i) = 0
  simpa only [map_zero,Pi.zero_apply] using h i 0

theorem linear_model.direction [Finite σ] (h : linear_model e v p w)
    (ha : ∀ i, (a i).fst = 0) (i : τ) :
    MvPolynomial.aeval a (w i) = (0,v (p (affine_direction e a)) i) :=
  dual_value.unique ⟨w i,h i,rfl⟩ (dual_value.linear e ha
    ((LinearMap.proj i) ∘ₗ v.toLinearMap ∘ₗ p))

theorem linear_model.projected [Finite σ] (h : linear_model e v p w)
    {b : σ → TrivSqZeroExt ℂ ℂ} (ha : ∀ i, (a i).fst = 0) (hb : ∀ i, (b i).fst = 0)
    (hw : ∀ i, MvPolynomial.aeval a (w i) = MvPolynomial.aeval b (w i)) :
    p (affine_direction e a) = p (affine_direction e b) := by
  apply v.injective
  funext i
  exact congrArg TrivSqZeroExt.snd
    ((h.direction ha i).symm.trans ((hw i).trans (h.direction hb i)))

end BMSZ.Orbit.Eigenflag
