import CombUnipotent.Analysis.OpenCellCompactWalPencil

/-! # Intertwining real structures of the same square without choosing a normal form -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Compact.Wallach
open scoped Classical ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  (J : V →ₗ⋆[ℂ] V) (L : W →ₗ⋆[ℂ] W)
  (s : ℝ) (hs : s = 1 ∨ s = -1)
  (hj : ∀ v, J (J v) = s • v) (hl : ∀ w, L (L w) = s • w)
  (f : V ≃ₗ[ℂ] W)

include hs hj hl in
theorem real_equiv (h : Module.finrank ℂ V = Module.finrank ℂ W) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ x, e (J x) = L (e x) := by
  let f := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h |>.some
  let r := reflected J L s f
  let y : V →ₗ[ℂ] W := Complex.I • (f.toLinearMap - r)
  obtain ⟨t,ht⟩ := avoids (f.symm.toLinearMap.comp y)
  let T : V →ₗ[ℂ] W := f.toLinearMap + r + (t:ℂ) • y
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply ht
    apply f.injective
    rw [map_zero,map_add,map_smul,map_smul,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    change f x + r x + (t:ℂ) • (Complex.I • (f x - r x)) = 0 at hx
    change (2:ℂ) • f x + ((t:ℂ)+Complex.I) • (Complex.I • (f x - r x)) = 0
    rw [add_smul,smul_smul Complex.I,Complex.I_mul_I,neg_one_smul]
    rw [two_smul]
    rwa [show f x + f x + ((t:ℂ) • (Complex.I • (f x - r x)) + -(f x - r x)) =
      f x + r x + (t:ℂ) • (Complex.I • (f x - r x)) by abel]
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi
  refine ⟨LinearEquiv.ofBijective T ⟨hi,hb⟩,fun x ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := symmetric J L s hs hj hl f x
  change f (J x) + r (J x) + (t:ℂ) • (Complex.I • (f (J x) - r (J x))) =
    L (f x + r x + (t:ℂ) • (Complex.I • (f x - r x)))
  rw [map_add,map_add,map_smulₛₗ,map_smulₛₗ,map_sub,Complex.conj_ofReal,Complex.conj_I,
    show r (J x) = L (f x) from h₁,show L (r x) = f (J x) from h₂,neg_smul,
    ← smul_neg,neg_sub,add_comm (f (J x))]

end BMSZ.Analysis.OpenCell.Compact.Wallach
