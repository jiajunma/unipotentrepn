import CombUnipotent.Orbit.Eigenflag.ExpandAtZero
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Testing polynomial identities on dual-number solutions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

/-- All polynomials vanishing on the indicated subset in
linear coordinates. The reduced ideal can contain additional
equations beyond any chosen list. -/
def vanishing_set (e : E ≃ₗ[ℂ] (σ → ℂ)) (S : Set E) : Set (MvPolynomial σ ℂ) :=
  {p | ∀ x ∈ S, MvPolynomial.aeval (e x) p = 0}

/-- A single polynomial represents the function on all ordinary
points and gives the asserted dual value at a. -/
def dual_value (e : E ≃ₗ[ℂ] (σ → ℂ)) (a : σ → TrivSqZeroExt ℂ ℂ)
    (f : E → ℂ) (t : TrivSqZeroExt ℂ ℂ) : Prop :=
  ∃ p : MvPolynomial σ ℂ, (∀ x, MvPolynomial.aeval (e x) p = f x) ∧
    MvPolynomial.aeval a p = t

theorem dual_value.zero_on (h : dual_value e a f t)
    (ha : polynomial_velocity (vanishing_set e S) a)
    (hf : ∀ x ∈ S, f x = 0) : t = 0 := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ha.2 p (fun x hx ↦ (hp x).trans (hf x hx))

theorem dual_value.constant (e : E ≃ₗ[ℂ] (σ → ℂ)) (a : σ → TrivSqZeroExt ℂ ℂ)
    (c : ℂ) : dual_value e a (fun _ ↦ c) (c,0) := by
  refine ⟨MvPolynomial.C c,fun x ↦ ?_,?_⟩
  · simp
  · rw [MvPolynomial.aeval_C]; rfl

theorem dual_value.coord (e : E ≃ₗ[ℂ] (σ → ℂ)) (a : σ → TrivSqZeroExt ℂ ℂ)
    (i : σ) : dual_value e a (fun x ↦ e x i) (a i) :=
  ⟨MvPolynomial.X i,fun _ ↦ MvPolynomial.aeval_X _ _,MvPolynomial.aeval_X _ _⟩

theorem dual_value.add (h : dual_value e a f t) (k : dual_value e a g u) :
    dual_value e a (fun x ↦ f x + g x) (t+u) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨p+q,fun x ↦ by rw [map_add,hp,hq],map_add _ _ _⟩

theorem dual_value.mul (h : dual_value e a f t) (k : dual_value e a g u) :
    dual_value e a (fun x ↦ f x * g x) (t*u) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨p*q,fun x ↦ by rw [map_mul,hp,hq],map_mul _ _ _⟩

end BMSZ.Orbit.Eigenflag
