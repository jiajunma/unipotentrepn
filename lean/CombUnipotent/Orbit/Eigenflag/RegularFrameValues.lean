import CombUnipotent.Orbit.Eigenflag.ChartSpecialization
import CombUnipotent.Orbit.Eigenflag.PlaneSeparator

/-! # Regular vector operations for the normalized bracket frame -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap
variable {σ : Type*} {E V W : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f : E → ℂ} {t : TrivSqZeroExt ℂ ℂ} {z : E}

variable {F G : E → V}

theorem regular_vector.add (hf : regular_vector e F) (hg : regular_vector e G) :
    regular_vector e (fun y ↦ F y + G y) := by
  intro l
  simp only [map_add]
  exact regular.add (hf l) (hg l)

theorem regular_vector.sub (hf : regular_vector e F) (hg : regular_vector e G) :
    regular_vector e (fun y ↦ F y - G y) := by
  intro l
  simp only [map_sub]
  exact regular.sub (hf l) (hg l)

theorem regular_vector.scale (hf : regular e f) (hg : regular_vector e F) :
    regular_vector e (fun y ↦ f y • F y) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact regular.mul hf (hg l)

theorem regular_vector.sum {ι : Type*} [Fintype ι] {A : ι → E → V}
    (h : ∀ i, regular_vector e (A i)) : regular_vector e (fun y ↦ ∑ i, A i y) := by
  intro l
  simp only [map_sum]
  exact regular.sum (fun i ↦ h i l)

theorem regular_vector.affine [Finite σ] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (v : V) (A : E →ₗ[ℂ] V) : regular_vector e (fun y ↦ v + A y) :=
  (regular_vector.const e v).add
    (variation.linear (a := 0) e (fun _ ↦ rfl) A).regular

end BMSZ.Orbit.Eigenflag
