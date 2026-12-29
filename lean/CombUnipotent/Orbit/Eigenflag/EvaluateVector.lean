import CombUnipotent.Orbit.Eigenflag.BilinearVariation

/-! # Existence of first variations for every regular family -/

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

theorem rational_value.fst (h : rational_value e a f t) (ha : ∀ i, (a i).fst = 0) :
    t.fst = f 0 := by
  have h₁ := h.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
  have he : (fun i ↦ TrivSqZeroExt.fstHom ℂ ℂ ℂ (a i)) = (0 : σ → ℂ) := funext ha
  rw [he] at h₁
  exact h₁.origin

theorem rational_value.scale (h : rational_value e a f t)
    (ha : ∀ i, (a i).fst = 0) (v : V) :
    variation e a (fun y ↦ f y • v) (t.snd • v) := by
  intro l
  have k := h.mul (rational_value.constant e a (l v))
  simp only [map_smul,smul_eq_mul]
  refine Eq.mpr (congrArg (rational_value e a _) ?_) k
  apply TrivSqZeroExt.ext
  · change f 0 * l v = t.fst * l v
    rw [h.fst ha]
  · change t.snd * l v = t.fst * 0 + t.snd * l v
    rw [mul_zero,zero_add]

/-- A regular vector has a first variation at every centered local
point. No differentiability assumption is needed. -/
theorem regular_vector.evaluate [FiniteDimensional ℂ V]
    (h : regular_vector e F) (hx : local_point a) (ha : ∀ i, (a i).fst = 0) :
    ∃ x, variation e a F x := by
  let d := Module.finBasis ℂ V
  choose c hc using fun i ↦ (h (d.coord i)).evaluate hx
  have hv := variation.sum (fun i ↦ (hc i).scale ha (d i))
  have he (y : E) : ∑ i, d.coord i (F y) • d i = F y := d.sum_repr _
  simp only [he] at hv
  exact ⟨_,hv⟩

theorem regular_vector.map (h : regular_vector e F) (p : V →ₗ[ℂ] W) :
    regular_vector e (fun y ↦ p (F y)) := fun l ↦ h (l ∘ₗ p)

theorem regular_vector.congr (h : regular_vector e F)
    (k : near_zero e (fun y ↦ F y = H y)) : regular_vector e H :=
  fun l ↦ (rational_value.congr (h l) (g := fun y ↦ l (H y))
    (k.mono fun _ hy ↦ congrArg l hy)).regular

end BMSZ.Orbit.Eigenflag
