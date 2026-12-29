import CombUnipotent.Analysis.NativeRallisDilationFrame

/-! # A projection estimate transverse to a linear stabilizer -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

variable {E A B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

theorem linear_retraction (L : E →L[ℝ] B) :
    ∃ Q : B →L[ℝ] E, ∀ x, L (Q (L x)) = L x := by
  let e := L.toLinearMap
  obtain ⟨a,ha⟩ := e.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨Q,hQ⟩ := a.exists_extend
  refine ⟨Q.toContinuousLinearMap,fun x ↦ ?_⟩
  have he : Q (e x) = a (e.rangeRestrict x) := DFunLike.congr_fun hQ (e.rangeRestrict x)
  exact (congrArg e he).trans (congrArg Subtype.val (DFunLike.congr_fun ha (e.rangeRestrict x)))

/-- If a chart maps the kernel of its tangent constraint into the stabilizer,
the projection to that kernel gives a linear bound on distance to the latter. -/
theorem transverse (L : A →L[ℝ] B) {e : E →L[ℝ] A} {u : E → A}
    (h : HasStrictFDerivAt u e 0)
    (hk : ∀ᶠ x in 𝓝 0, L (e x) = 0 → L (u x) = 0) :
    ∃ (p : E →L[ℝ] E) (C : ℝ), 0 ≤ C ∧
      ∀ᶠ x in 𝓝 0, L (u (p x)) = 0 ∧ ‖u x - u (p x)‖ ≤ C * ‖L (u x)‖ := by
  obtain ⟨Q,hQ⟩ := linear_retraction (L.comp e)
  let p := ContinuousLinearMap.id ℝ E - Q.comp (L.comp e)
  have hp (x) : L (e (p x)) = 0 := by
    change L (e (x - Q (L (e x)))) = 0
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr (hQ x).symm
  let F := fun x ↦ p x + Q (L (u x))
  have hf : HasStrictFDerivAt F (ContinuousLinearMap.id ℝ E) 0 := by
    refine (p.hasStrictFDerivAt.add (Q.comp_hasStrictFDerivAt
      (L.comp_hasStrictFDerivAt h))).congr_fderiv ?_
    exact sub_add_cancel _ _
  obtain ⟨U,hU,hu⟩ := strict_control hf
  obtain ⟨b,V,hV,hv⟩ := h.exists_lipschitzOnWith
  refine ⟨p,b * (2*‖Q‖),by positivity,?_⟩
  have hp' : Tendsto p (𝓝 0) (𝓝 0) := by simpa using p.continuous.tendsto 0
  filter_upwards [hU,hV,hp' hU,hp' hV,hp'.eventually hk] with x h₁ h₂ h₃ h₄ h₅
  have hx := h₅ (hp x)
  have hpx : p (p x) = p x := by
    change p x - Q (L (e (p x))) = p x
    rw [hp,map_zero,sub_zero]
  have he : F x - F (p x) = Q (L (u x)) := by simp [F,hx,hpx]
  refine ⟨hx,?_⟩
  have hl := hv.dist_le_mul x h₂ (p x) h₄
  rw [dist_eq_norm,dist_eq_norm] at hl
  rw [mul_assoc,mul_assoc]
  refine hl.trans (mul_le_mul_of_nonneg_left ((hu x h₁ _ h₃).trans ?_) b.coe_nonneg)
  rw [he]
  exact mul_le_mul_of_nonneg_left (Q.le_opNorm _) (by norm_num)

end BMSZ.Analysis.StarExact.Dilation
