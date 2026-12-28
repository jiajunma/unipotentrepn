import CombUnipotent.Theory.GoodIntegralProduct

/-! # Smooth global parameters for an open ball -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open scoped ContDiff

namespace Directional.Slice

theorem ball {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    ∃ f g : E → E, ContDiff ℝ ∞ f ∧ (∀ x, ‖f x‖ < r) ∧ (∀ x, g (f x) = x) ∧
      (∀ x, ‖x‖ < r → f (g x) = x ∧ ContDiffAt ℝ ∞ g x) := by
  let a (x : E) := Real.sqrt (1 + ‖x‖ ^ 2)
  let b (x : E) := Real.sqrt (r ^ 2 - ‖x‖ ^ 2)
  let f (x : E) := (r / a x) • x
  let g (x : E) := (b x)⁻¹ • x
  have ha (x : E) : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have ha' (x : E) : 0 < a x := Real.sqrt_pos.mpr (ha x)
  have hs (x : E) : r ^ 2 - ‖f x‖ ^ 2 = (r / a x) ^ 2 := by
    dsimp only [f]
    rw [norm_smul,Real.norm_of_nonneg (div_pos hr (ha' x)).le,mul_pow,div_pow]
    unfold a
    rw [Real.sq_sqrt (ha x).le]
    field_simp
    ring
  refine ⟨f,g,?_,?_,?_,?_⟩
  · have h : ContDiff ℝ ∞ a :=
      (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x ↦ (ha x).ne')
    exact (contDiff_const.div h fun x ↦ (ha' x).ne').smul contDiff_id
  · intro x
    apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
    rw [← sub_pos,hs]
    exact sq_pos_of_pos (div_pos hr (ha' x))
  · intro x
    have h : b (f x) = r / a x := by
      unfold b
      rw [hs,Real.sqrt_sq (div_pos hr (ha' x)).le]
    change (b (f x))⁻¹ • (r / a x) • x = x
    rw [h,inv_smul_smul₀ (div_pos hr (ha' x)).ne']
  · intro x hx
    have hb : 0 < r ^ 2 - ‖x‖ ^ 2 :=
      sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg x) hr.le).mpr hx)
    have hb' : 0 < b x := Real.sqrt_pos.mpr hb
    constructor
    · have h : 1 + ‖g x‖ ^ 2 = (r / b x) ^ 2 := by
        dsimp only [g]
        rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb').le,mul_pow,inv_pow,div_pow]
        unfold b
        rw [Real.sq_sqrt hb.le]
        field_simp
        ring
      have e : a (g x) = r / b x := by
        unfold a
        rw [h,Real.sqrt_sq (div_pos hr hb').le]
      change (r / a (g x)) • (b x)⁻¹ • x = x
      rw [e,div_div_cancel₀ hr.ne',smul_inv_smul₀ hb'.ne']
    · have h : ContDiffAt ℝ ∞ b x :=
        (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hb.ne'
      exact (h.inv hb'.ne').smul contDiffAt_id

end Directional.Slice

end BMSZ.Theory.GoodIntegral
