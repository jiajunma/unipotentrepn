import CombUnipotent.Symmetric.MarkedDetCover

/-!
# Exponential curves on the determinant cover

The lifted one-parameter subgroups have a unique phase. The formula
uses all numbered lines and therefore also covers an empty torus.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Finset

variable {n : ℕ} {x : Marked n} {u : Bool}

theorem ray_zero : ray (0 : x.motions u) = 1 := by
  apply torus_ext
  intro i
  exact Complex.exp_zero

theorem ray_add (v w : x.motions u) : ray (v+w) = ray v * ray w := by
  apply torus_ext
  intro i
  exact Complex.exp_add (v.val i) (w.val i)

theorem ray_onto (x : Marked n) : Function.Surjective (ray (x := x) (u := true)) := by
  intro z
  obtain ⟨g, rfl⟩ := x.unitaryLayout.coordinateEquiv.surjective z
  obtain ⟨v, rfl⟩ := (RealTorus.exponential_orbit g).mpr (Subsingleton.elim _ _)
  exact ⟨x.unitaryLayout.velocity v, (x.unitaryLayout.coordinate_exp v).symm⟩

theorem derivative_sub (w w' : Fin n → ℤ) (v : x.motions u) :
    derivative (w - w') v = derivative w v - derivative w' v := by
  simp [derivative, sub_div, sub_mul, sum_sub_distrib]

theorem derivative_smul (w : Fin n → ℤ) (v : x.motions u) (a : ℝ) :
    derivative w (a • v) = (a : ℂ) * derivative w v := by
  unfold derivative
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by simp [Algebra.smul_def, mul_left_comm]

theorem weight_rule {G : Type} [Monoid G] (f : x.motions u → G)
    (h0 : f 0 = 1) (h : ∀ v v', f (v+v') = f v * f v') (χ : G →* ℂ) (w : Fin n → ℤ) :
    (∀ v, HasDerivAt (fun a : ℝ ↦ χ (f (a • v))) (derivative w v) 0) ↔
      ∀ v, χ (f v) = Complex.exp (derivative w v) := by
  constructor
  · intro hd v
    have ht := RealTorus.one_parameter (fun a : ℝ ↦ χ (f (a • v))) (derivative w v)
      (fun a b ↦ by rw [add_smul, h, map_mul]) (by rw [zero_smul, h0, map_one]) (hd v) 1
    simpa using ht
  · intro he v
    simp only [he, derivative_smul]
    simpa using RealTorus.exp_curve (derivative w v) 0

theorem weight_iff (χ : x.torus u →* ℂ) (w : Fin n → ℤ) :
    HasWeight χ w ↔ ∀ v, χ (ray v) = Complex.exp (derivative w v) :=
  weight_rule ray ray_zero ray_add χ w

namespace Det

theorem half_trace (v : x.motions true) : derivative 1 v = (∑ i, v.val i) / 2 := by
  simp only [derivative, Pi.one_apply, Int.cast_one, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

theorem square_exp (v : x.motions true) :
    Complex.exp (derivative 1 v) ^ 2 = (x.determinant (ray v) : ℂ) := by
  rw [half_trace, sq, ← Complex.exp_add, add_halves, Complex.exp_sum, x.determinant_val]
  rfl

def up (v : x.motions true) : x.detCover :=
  ⟨(ray v, Units.mk0 (Complex.exp (derivative 1 v)) (Complex.exp_ne_zero _)),
    Units.ext (square_exp v)⟩

theorem project_up (v : x.motions true) : project x (up v) = ray v := rfl

theorem phase_up (v : x.motions true) : phase x (up v) = Complex.exp (derivative 1 v) := rfl

theorem up_zero : up (0 : x.motions true) = 1 := by
  apply ext
  · exact ray_zero
  · rw [phase_up, map_one, half_trace]
    simp

theorem up_add (v w : x.motions true) : up (v+w) = up v * up w := by
  apply ext
  · exact ray_add v w
  · simp only [map_mul, phase_up, half_trace, Submodule.coe_add, Pi.add_apply, sum_add_distrib,
      add_div, Complex.exp_add]

theorem unique_up (f : x.motions true → x.detCover)
    (hp : ∀ v, project x (f v) = ray v) (hm : ∀ v w, f (v+w) = f v * f w) : f = up := by
  funext v
  apply ext (hp v)
  have he : (2:ℝ)⁻¹ • v + (2:ℝ)⁻¹ • v = v := by
    rw [← two_smul ℝ, smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← he, hm, up_add, map_mul, map_mul, ← sq, ← sq, phase_sq, phase_sq, hp, project_up]

theorem decomposition (g : x.detCover) : ∃ v, g = up v ∨ g = deck x * up v := by
  obtain ⟨v, hv⟩ := x.ray_onto (project x g)
  exact ⟨v, fiber hv.symm⟩

def HasLiftWeight (χ : x.detCover →* ℂ) (w : Fin n → ℤ) : Prop :=
  ∀ v : x.motions true, HasDerivAt (fun a : ℝ ↦ χ (up (a • v))) (derivative w v) 0

theorem lift_weight_iff (χ : x.detCover →* ℂ) (w : Fin n → ℤ) :
    HasLiftWeight χ w ↔ ∀ v, χ (up v) = Complex.exp (derivative w v) :=
  weight_rule up up_zero up_add χ w

theorem phase_weight (x : Marked n) : HasLiftWeight (phase x) 1 :=
  (lift_weight_iff _ _).mpr phase_up

end Det

end BMSZ.Counting.Symmetric.Marked
