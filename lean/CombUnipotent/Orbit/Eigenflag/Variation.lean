import CombUnipotent.Orbit.Eigenflag.RegularInverse
import CombUnipotent.Orbit.Eigenflag.OperatorValue

/-! # Vector-valued regular germs on dual points -/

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

/-- Componentwise regularity, independent of the output basis. -/
def regular_vector (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → V) : Prop :=
  ∀ l : Dual ℂ V, regular e (fun y ↦ l (F y))

/-- Evaluation in the dual numbers with prescribed first-order part. -/
def variation (e : E ≃ₗ[ℂ] (σ → ℂ)) (a : σ → TrivSqZeroExt ℂ ℂ)
    (F : E → V) (x : V) : Prop :=
  ∀ l : Dual ℂ V, rational_value e a (fun y ↦ l (F y)) (l (F 0),l x)

theorem variation.regular (h : variation e a F x) : regular_vector e F :=
  fun l ↦ (h l).regular

theorem vector_value.variation (h : vector_value e a F x) : variation e a F x := by
  intro l
  obtain ⟨p,hp,he⟩ := h l
  rw [← he]
  exact (rational_value.polynomial e a p).congr (near_zero.all hp)

theorem variation.linear [Finite σ] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (ha : ∀ i, (a i).fst = 0) (p : E →ₗ[ℂ] V) :
    variation e a p (p (affine_direction e a)) :=
  (vector_value.linear e ha p).variation

theorem variation.const (e : E ≃ₗ[ℂ] (σ → ℂ)) (a : σ → TrivSqZeroExt ℂ ℂ)
    (x : V) : variation e a (fun _ ↦ x) 0 := (vector_value.const e a x).variation

theorem variation.map (h : variation e a F x) (p : V →ₗ[ℂ] W) :
    variation e a (fun y ↦ p (F y)) (p x) := fun l ↦ h (l ∘ₗ p)

theorem variation.add (h : variation e a F x) (k : variation e a H z) :
    variation e a (fun y ↦ F y + H y) (x+z) := by
  intro l
  simp only [map_add]
  exact (h l).add (k l)

theorem variation.sub (h : variation e a F x) (k : variation e a H z) :
    variation e a (fun y ↦ F y - H y) (x-z) := by
  intro l
  simp only [map_sub]
  exact (h l).sub (k l)

theorem variation.zero_on (h : variation e a F x) (ha : local_point a)
    (k : near_zero e (fun y ↦ F y = 0)) : x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ x).mp
  intro l
  exact congrArg TrivSqZeroExt.snd
    ((h l).zero_on ha (k.mono (fun y hy ↦ by rw [hy,map_zero])))

end BMSZ.Orbit.Eigenflag
