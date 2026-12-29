import CombUnipotent.Orbit.Eigenflag.AffineDirection

/-! # The dual value of a vector-valued polynomial -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

variable {F : E → V} {G : E → W} {x : V} {y : W}

/-- A vector-valued polynomial evaluated at a centered
dual point. The ordinary term is the value at zero. -/
def vector_value (e : E ≃ₗ[ℂ] (σ → ℂ)) (a : σ → TrivSqZeroExt ℂ ℂ)
    (F : E → V) (x : V) : Prop :=
  ∀ l : Dual ℂ V, dual_value e a (fun b ↦ l (F b)) (l (F 0),l x)

theorem vector_value.zero_on (h : vector_value e a F x)
    (ha : polynomial_velocity (vanishing_set e S) a)
    (hf : ∀ b ∈ S, F b = 0) : x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ x).mp
  intro l
  exact congrArg TrivSqZeroExt.snd
    ((h l).zero_on ha (fun b hb ↦ by rw [hf b hb,map_zero]))

theorem vector_value.const (e : E ≃ₗ[ℂ] (σ → ℂ)) (a : σ → TrivSqZeroExt ℂ ℂ)
    (x : V) : vector_value e a (fun _ ↦ x) 0 := by
  intro l
  rw [map_zero]
  exact dual_value.constant e a (l x)

theorem vector_value.linear [Finite σ] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (ha : ∀ i, (a i).fst = 0) (p : E →ₗ[ℂ] V) :
    vector_value e a p (p (affine_direction e a)) := by
  intro l
  rw [map_zero,map_zero]
  exact dual_value.linear e ha (l ∘ₗ p)

theorem vector_value.map (h : vector_value e a F x) (p : V →ₗ[ℂ] W) :
    vector_value e a (fun b ↦ p (F b)) (p x) := fun l ↦ h (l ∘ₗ p)

theorem vector_value.add {H : E → V} {z : V} (h : vector_value e a F x)
    (k : vector_value e a H z) : vector_value e a (fun b ↦ F b + H b) (x+z) := by
  intro l
  simp only [map_add]
  exact (h l).add (k l)

theorem vector_value.sub {H : E → V} {z : V} (h : vector_value e a F x)
    (k : vector_value e a H z) : vector_value e a (fun b ↦ F b - H b) (x-z) := by
  intro l
  simp only [map_sub]
  exact (h l).sub (k l)

end BMSZ.Orbit.Eigenflag
