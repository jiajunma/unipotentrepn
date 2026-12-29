import CombUnipotent.Symmetric.MarkedWeightSmooth

/-! # Squares on the identity component and absolute values on every component -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Finset Det

variable {n : ℕ} {x : Marked n} {u : Bool} {w : Fin n → ℤ}

theorem ray_square (z : x.torus u) : ∃ v, ray v = z ^ 2 := by
  cases u
  · obtain ⟨a, rfl⟩ := x.linearLayout.coordinateEquiv.surjective z
    have he : RealTorus.component (a * a) = 1 := by
      rw [RealTorus.component_mul]
      exact funext fun i ↦ Int.units_mul_self _
    obtain ⟨v, hv⟩ := (RealTorus.exponential_orbit _).mpr he
    exact ⟨x.linearLayout.velocity v, by
      rw [← x.linearLayout.coordinate_exp, hv, map_mul, sq]⟩
  · exact ray_onto x _

theorem exp_derivative_square (w : Fin n → ℤ) (v : x.motions u) :
    Complex.exp (derivative w v) ^ 2 = x.latticeChar u w (ray v) := by
  rw [sq, ← Complex.exp_add, derivative, ← sum_add_distrib, Complex.exp_sum]
  unfold latticeChar
  apply prod_congr rfl
  intro i _
  rw [values_ray, ← Complex.exp_intCast_mul]
  congr 1
  ring

theorem HasWeight.square_on_ray {χ : x.torus u →* ℂ} (h : HasWeight χ w) (v : x.motions u) :
    χ (ray v) ^ 2 = x.latticeChar u w (ray v) := by
  rw [(weight_iff χ w).mp h]
  exact exp_derivative_square w v

theorem HasWeight.norm_square {χ : x.torus u →* ℂ} (h : HasWeight χ w) (z : x.torus u) :
    ‖χ z‖ ^ 2 = ‖x.latticeChar u w z‖ := by
  obtain ⟨v, hv⟩ := ray_square z
  have he := congrArg norm (h.square_on_ray v)
  rw [hv, map_pow, map_pow, norm_pow, norm_pow, norm_pow] at he
  exact (sq_eq_sq₀ (sq_nonneg _) (norm_nonneg _)).mp he

theorem Det.deck_square (x : Marked n) : deck x ^ 2 = 1 := by
  apply Det.ext
  · rw [map_pow, map_one]
    exact one_pow 2
  · rw [map_pow, map_one]
    change (-1 : ℂ) ^ 2 = 1
    norm_num

theorem Det.HasLiftWeight.square {χ : x.detCover →* ℂ} (h : HasLiftWeight χ w)
    (g : x.detCover) : χ g ^ 2 = x.latticeChar true w (project x g) := by
  obtain ⟨v, rfl | rfl⟩ := Det.decomposition g
  · rw [(lift_weight_iff χ w).mp h, project_up]
    exact exp_derivative_square w v
  · rw [map_mul, mul_pow, ← map_pow, Det.deck_square, map_one, one_mul, map_mul,
      show project x (deck x) = 1 from rfl, one_mul, project_up, (lift_weight_iff χ w).mp h]
    exact exp_derivative_square w v

theorem Det.HasLiftWeight.norm_square {χ : x.detCover →* ℂ} (h : HasLiftWeight χ w)
    (g : x.detCover) : ‖χ g‖ ^ 2 = ‖x.latticeChar true w (project x g)‖ := by
  rw [← norm_pow, h.square]

end BMSZ.Counting.Symmetric.Marked
