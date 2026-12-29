import CombUnipotent.Howe.WeylAdjoints

/-!
# Recovering the skew endomorphism on the opposite space

Evaluate the adjoint identity on rank one maps to test every
vector, or every linear functional, of the remaining factor. If
the testing space vanishes take the zero endomorphism.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe BMSZ.AC.Isometry
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {T : End ℂ (V →ₗ[ℂ] W)}

theorem full_skew_post (hd : C.IsHoweDual D)
    (h : Centralizes ((positive C).preHowe W) T)
    (hs : ∀ f g, C.homB D f (T g) = C.homB D g (T f)) :
    ∃ A : D.g, ∀ f, T f = A.val.comp f := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨0,fun _ ↦ Subsingleton.elim _ _⟩
  | inr hV =>
    obtain ⟨A,ha⟩ := C.full_rect_pre h
    simp_rw [ha] at hs
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one ℂ hx
    have he (y : W) : D.bilAdjoint D A y = -A y := by
      have e := DFunLike.congr_fun (C.trace_skew_post D hd A hs (l.smulRight y)) x
      simpa only [LinearMap.comp_apply,LinearMap.neg_apply,LinearMap.smulRight_apply,
        hl,one_smul] using e
    refine ⟨⟨A,?_⟩,ha⟩
    intro v w
    rw [← D.bilAdjoint_spec D,he,map_neg,neg_add_cancel]

theorem full_skew_pre (hd : C.IsHoweDual D)
    (h : Centralizes ((positive D).postHowe V) T)
    (hs : ∀ f g, C.homB D f (T g) = C.homB D g (T f)) :
    ∃ A : C.g, ∀ f, T f = f.comp A.val := by
  cases subsingleton_or_nontrivial W with
  | inl h => exact ⟨0,fun _ ↦ Subsingleton.elim _ _⟩
  | inr hW =>
    obtain ⟨A,ha⟩ := C.full_rect_post D hd h
    simp_rw [ha] at hs
    obtain ⟨w,hw⟩ := exists_ne (0 : W)
    have he (x : V) : C.bilAdjoint C A x = -A x := by
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro l
      rw [map_sub,sub_eq_zero,map_neg]
      apply smul_left_injective ℂ hw
      dsimp only
      rw [neg_smul]
      exact DFunLike.congr_fun (C.trace_skew_pre D hd A hs (l.smulRight w)) x
    refine ⟨⟨A,?_⟩,ha⟩
    intro v w
    rw [← C.bilAdjoint_spec C,he,map_neg,neg_add_cancel]

end BMSZ.ClassicalSpace
