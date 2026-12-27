import CombUnipotent.Analysis.OpenCellCompactWalCharacter

/-! # Selecting an invertible real member of a complex pencil -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Compact.Wallach
open scoped Classical ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  (J : V →ₗ⋆[ℂ] V) (L : W →ₗ⋆[ℂ] W)
  (s : ℝ) (hs : s = 1 ∨ s = -1)
  (hj : ∀ v, J (J v) = s • v) (hl : ∀ w, L (L w) = s • w)
  (f : V ≃ₗ[ℂ] W)

open Module.End
theorem avoids (a : V →ₗ[ℂ] V) :
    ∃ t : ℝ, ∀ x, (2:ℂ) • x + ((t:ℂ)+Complex.I) • a x = 0 → x = 0 := by
  have he (t : ℝ) : (t:ℂ)+Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp at this
  let u : ℝ → ℂ := fun t ↦ (-2)/((t:ℂ)+Complex.I)
  have hu : Function.Injective u := by
    intro x y e
    have h := (div_eq_div_iff (he x) (he y)).mp e
    exact Complex.ofReal_injective (add_right_cancel (mul_left_cancel₀ (by norm_num) h)).symm
  obtain ⟨t,ht⟩ := (Set.Finite.preimage hu.injOn (finite_hasEigenvalue a)).exists_notMem
  refine ⟨t,fun x h ↦ ?_⟩
  have hx : a x = u t • x := by
    rw [show u t = ((t:ℂ)+Complex.I)⁻¹*(-2) from (div_eq_inv_mul _ _),mul_smul,
      eq_inv_smul_iff₀ (he t),neg_smul]
    exact eq_neg_of_add_eq_zero_right h
  by_contra hn
  exact ht (hasEigenvalue_of_hasEigenvector (f := a) (x := x) (μ := u t)
    ⟨mem_eigenspace_iff.mpr hx,hn⟩)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
def reflected : V →ₗ[ℂ] W where
  toFun x := s • L (f (J x))
  map_add' x y := by rw [map_add,map_add,map_add,smul_add]
  map_smul' c x := by
    rw [map_smulₛₗ,map_smul,map_smulₛₗ,starRingEnd_self_apply,RingHom.id_apply,smul_comm]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
include hs hj hl in
theorem symmetric (x : V) :
    reflected J L s f (J x) = L (f x) ∧ L (reflected J L s f x) = f (J x) := by
  change s • L (f (J (J x))) = L (f x) ∧ L (s • L (f (J x))) = f (J x)
  rw [hj]
  rcases hs with he|he <;> simp [he,hl]

end BMSZ.Analysis.OpenCell.Compact.Wallach
