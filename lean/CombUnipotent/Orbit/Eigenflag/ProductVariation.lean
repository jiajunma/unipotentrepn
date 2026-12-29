import CombUnipotent.Orbit.Eigenflag.InverseVariation

/-! # Regular values and first variations in product coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

variable {F : E → V} {G : E → W} {x : V} {y : W}

variable {H : E → V} {z : V}

theorem variation.prod (h : variation e a F x) (k : variation e a G y) :
    variation e a (fun b ↦ (F b,G b)) (x,y) := by
  have hu := (h.map (LinearMap.inl ℂ V W)).add (k.map (LinearMap.inr ℂ V W))
  simpa only [LinearMap.inl_apply,LinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using hu

theorem regular_vector.prod (h : regular_vector e F) (k : regular_vector e G) :
    regular_vector e (fun b ↦ (F b,G b)) := by
  intro l
  have hu := (h (l ∘ₗ LinearMap.inl ℂ V W)).add (k (l ∘ₗ LinearMap.inr ℂ V W))
  simpa only [comp_apply,← map_add,LinearMap.inl_apply,LinearMap.inr_apply,
    Prod.mk_add_mk,add_zero,zero_add] using hu

theorem first_variation.of_vector {F D : E → E} (h₀ : F 0 = 0)
    (h : ∀ a : σ → TrivSqZeroExt ℂ ℂ, local_point a → (∀ i, (a i).fst = 0) →
      variation e a F (D (affine_direction e a))) : first_variation e F D := by
  intro a hx ha i
  have hm := h a hx ha ((LinearMap.proj i) ∘ₗ e.toLinearMap)
  rw [h₀,map_zero] at hm
  exact hm

end BMSZ.Orbit.Eigenflag
