import CombUnipotent.Analysis.PositiveClassicalPair
import CombUnipotent.Analysis.SymplecticSumGraded

/-! # The two graded dimensions produce an intertwiner for J and L -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Classification
open Module ClassicalSpace OrthogonalSum
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

omit [FiniteDimensional ℂ V] in
theorem grade_eq (x : V) :
    grades C (C.S x) = ((grades C x).1,-(grades C x).2) := by
  apply Prod.ext
  · apply Subtype.ext
    change plus C (C.S x) = plus C x
    rw [plus_apply,plus_apply,C.S_sq,add_comm]
  · apply Subtype.ext
    change minus C (C.S x) = -minus C x
    rw [minus_apply,minus_apply,C.S_sq,← smul_neg,neg_sub]

theorem graded (hd : C.d = D.d) (hs : C.gradingSignature = D.gradingSignature) :
    ∃ f : V ≃ₗ[ℂ] W, ∀ x, f (C.L x) = D.L (f x) := by
  let p : C.S.eigenspace 1 ≃ₗ[ℂ] D.S.eigenspace 1 :=
    LinearEquiv.ofFinrankEq _ _ (congrArg Prod.fst hs)
  let q : C.S.eigenspace (-1) ≃ₗ[ℂ] D.S.eigenspace (-1) :=
    LinearEquiv.ofFinrankEq _ _ (congrArg Prod.snd hs)
  let f := ((grades C).trans (p.prodCongr q)).trans (grades D).symm
  have h (x : V) : grades D (f x) = (p (grades C x).1,q (grades C x).2) :=
    (grades D).apply_symm_apply _
  refine ⟨f,fun x ↦ ?_⟩
  apply (grades D).injective
  rw [C.L_eq_phase_S,D.L_eq_phase_S,hd,map_smul,map_smul,map_smul,h,grade_eq,grade_eq,h]
  simp

def ratio (x : ℝ) : ℂ := -((x : ℂ) + Complex.I) / conj ((x : ℂ) + Complex.I)

theorem ratio_injective : Function.Injective ratio := by
  have hn (x : ℝ) : conj ((x : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  intro x y e
  have h := congrArg Complex.im ((div_eq_div_iff (hn x) (hn y)).mp e)
  simp [Complex.mul_im] at h
  linarith

omit [FiniteDimensional ℂ W] in
theorem average (f : V ≃ₗ[ℂ] W) (g : V →ₗ[ℂ] W) :
    ∃ z : ℂ, Function.Injective (z • f.toLinearMap + conj z • g) := by
  let p : End ℂ V := f.symm.toLinearMap.comp g
  obtain ⟨_,⟨t,rfl⟩,hn⟩ :=
    (Set.infinite_range_of_injective ratio_injective).exists_notMem_finite p.finite_hasEigenvalue
  let z : ℂ := t + Complex.I
  have hz : conj z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [z] at this
  refine ⟨z,LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)⟩
  intro x hx
  change x = 0
  by_contra hn'
  have he : z • f x + conj z • g x = 0 := hx
  apply hn
  change p.HasEigenvalue (ratio t)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn'⟩
  apply f.injective
  change f (f.symm (g x)) = f ((-z / conj z) • x)
  rw [f.apply_symm_apply,map_smul]
  apply smul_right_injective W hz
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ hz,neg_smul]
  exact eq_neg_of_add_eq_zero_right he

theorem linear (hε : C.ε = D.ε) (hd : C.d = D.d)
    (hs : C.gradingSignature = D.gradingSignature) :
    ∃ f : V ≃ₗ[ℂ] W, (∀ x, f (C.J x) = D.J (f x)) ∧ ∀ x, f (C.L x) = D.L (f x) := by
  obtain ⟨f,hf⟩ := graded C D hd hs
  let w : ℂ := C.ε * C.d
  have hw : conj w = w := by
    rcases C.ε_cases with h|h <;> rcases C.d_cases with h'|h' <;> simp [w,h,h']
  have hw' : w * w = 1 := by
    rw [show w = C.ε * C.d from rfl,mul_mul_mul_comm,C.ε_sq,C.d_sq,mul_one]
  let g : V →ₗ[ℂ] W := w • D.J.comp (f.toLinearMap.comp C.J)
  have hg (x : V) : g x = w • D.J (f (C.J x)) := rfl
  have hj (x : V) : g (C.J x) = D.J (f x) := by
    rw [hg,C.J_sq,map_smul,map_smulₛₗ,hw,smul_smul,hw',one_smul]
  have hj' (x : V) : D.J (g x) = f (C.J x) := by
    rw [hg,map_smulₛₗ,hw,D.J_sq,← hε,← hd,smul_smul,hw',one_smul]
  obtain ⟨z,hz⟩ := average f g
  let e := LinearEquiv.ofInjectiveOfFinrankEq _ hz f.finrank_eq
  have he (x : V) : e x = z • f x + conj z • g x := rfl
  refine ⟨e,fun x ↦ ?_,fun x ↦ ?_⟩
  · rw [he,he,hj,map_add,map_smulₛₗ,map_smulₛₗ,hj',starRingEnd_self_apply,add_comm]
  · rw [he,he,hg,hg,C.comm,hf,hf,D.comm,map_add,map_smul,map_smul,map_smul]

end BMSZ.Analysis.Symplectic.Classification
