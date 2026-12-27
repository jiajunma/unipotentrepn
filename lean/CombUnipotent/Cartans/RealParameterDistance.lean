import CombUnipotent.Cartans.RealParameterReturnRows

/-! # Separating the regular translate by Euclidean distance -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Filter
open scoped RealInnerProductSpace

variable {E L W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup L] [Finite W]

theorem distance_sq (x y z : E) (h : ‖z‖ = ‖x‖) (t : ℝ) :
    ‖x + (t • x + y) - z‖ ^ 2 =
      ‖t • x + y‖ ^ 2 + (1 + t) * ‖x - z‖ ^ 2 + 2 * ⟪y, x - z⟫ := by
  rw [show x + (t • x + y) - z = (t • x + y) + (x - z) by abel,
    norm_add_sq_real,inner_add_left,real_inner_smul_left,inner_sub_right x,
    real_inner_self_eq_norm_sq,norm_sub_sq_real,h]
  ring

theorem far (x y z : E) (h : ‖z‖ = ‖x‖) (hne : z ≠ x) (d : ℕ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ‖((n : ℝ) * d) • x + y‖ < ‖x + (((n : ℝ) * d) • x + y) - z‖ := by
  have ht : 0 < (d : ℝ) * ‖x - z‖ ^ 2 := by
    have : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((-2 * ⟪y, x - z⟫) / ((d : ℝ) * ‖x-z‖ ^ 2)))] with n hn
  have hp := (div_lt_iff₀ ht).mp hn
  by_contra! hw
  have he := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [distance_sq x y z h] at he
  linarith only [he,hp,sq_nonneg ‖x-z‖]

theorem avoid_fixed (j : L →+ E) (w : W → E ≃ₗᵢ[ℝ] E)
    (faith : ∀ g, (∀ β, w g (j β) = j β) → ∀ x, w g x = x) :
    ∃ β, ∀ g, w g (j β) = j β → ∀ x, w g x = x := by
  let B := {g : W // ∃ β, w g (j β) ≠ j β}
  let _ := Fintype.ofFinite B
  let u (g : B) := w g.val (j g.property.choose) - j g.property.choose
  let f (g : B) : L →+ ℂ :=
    { toFun := fun β ↦ (⟪u g, w g.val (j β) - j β⟫ : ℝ)
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [map_add,map_add,add_sub_add_comm,inner_add_right,Complex.ofReal_add] }
  have hf (g : B) : ∃ β, f g β ≠ 0 := by
    refine ⟨g.property.choose,?_⟩
    change ((⟪u g,u g⟫ : ℝ) : ℂ) ≠ 0
    have hu : u g ≠ 0 := sub_ne_zero.mpr g.property.choose_spec
    rw [real_inner_self_eq_norm_sq,Complex.ofReal_ne_zero]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  obtain ⟨β,hβ⟩ := RealTorus.Coherent.avoid f (fun _ ↦ 0) hf Finset.univ
  refine ⟨β,fun g he ↦ faith g fun γ ↦ ?_⟩
  by_contra hn
  apply hβ ⟨g,γ,hn⟩ (Finset.mem_univ _)
  simp [f,he]

end BMSZ.Counting.Continuation.Wall
