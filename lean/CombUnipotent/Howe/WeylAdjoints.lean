import CombUnipotent.Howe.WeylRectangular

/-!
# Moving the two endomorphisms through the signed trace form

Use the same bilinear adjoint as in the Howe space. For right
multiplication the trace identity also uses cyclic permutation.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe BMSZ.AC.Isometry
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem post_adjoint (A : End ℂ W) (f g : V →ₗ[ℂ] W) :
    C.homB D (A.comp f) g = C.homB D f ((D.bilAdjoint D A).comp g) := by
  have he : C.bilAdjoint D (A.comp f) = (C.bilAdjoint D f).comp (D.bilAdjoint D A) := by
    symm
    apply C.bilAdjoint_unique
    intro x y
    rw [LinearMap.comp_apply,LinearMap.comp_apply,C.bilAdjoint_spec,D.bilAdjoint_spec]
  rw [homB_apply,homB_apply,he]
  rfl

omit [FiniteDimensional ℂ W] in
theorem pre_adjoint (A : End ℂ V) (f g : V →ₗ[ℂ] W) :
    C.homB D (f.comp A) g = C.homB D f (g.comp (C.bilAdjoint C A)) := by
  have he : C.bilAdjoint D (f.comp A) = (C.bilAdjoint C A).comp (C.bilAdjoint D f) := by
    symm
    apply C.bilAdjoint_unique
    intro x y
    rw [LinearMap.comp_apply,LinearMap.comp_apply,C.bilAdjoint_spec,C.bilAdjoint_spec]
  rw [homB_apply,homB_apply,he,LinearMap.comp_assoc,LinearMap.trace_comp_comm']
  rfl

omit [FiniteDimensional ℂ W] in
theorem post_skew_test (hd : C.IsHoweDual D) (T U : End ℂ (V →ₗ[ℂ] W))
    (he : ∀ f g, C.homB D (T f) g = C.homB D f (U g))
    (hs : ∀ f g, C.homB D f (T g) = C.homB D g (T f)) (g) : U g = -T g := by
  apply (C.howeSpace D hd).form_ext_right
  intro f
  change C.homB D f (U g) = C.homB D f (-T g)
  rw [← he,map_neg,hs,C.homB_swap D hd (T f),neg_neg]

theorem trace_skew_post (hd : C.IsHoweDual D) (A : End ℂ W)
    (hs : ∀ f g, C.homB D f (A.comp g) = C.homB D g (A.comp f)) (g : V →ₗ[ℂ] W) :
    (D.bilAdjoint D A).comp g = -(A.comp g) :=
  C.post_skew_test D hd (LinearMap.llcomp ℂ V W W A)
    (LinearMap.llcomp ℂ V W W (D.bilAdjoint D A)) (C.post_adjoint D A) hs g

omit [FiniteDimensional ℂ W] in
theorem trace_skew_pre (hd : C.IsHoweDual D) (A : End ℂ V)
    (hs : ∀ f g, C.homB D f (g.comp A) = C.homB D g (f.comp A)) (g : V →ₗ[ℂ] W) :
    g.comp (C.bilAdjoint C A) = -(g.comp A) :=
  C.post_skew_test D hd ((LinearMap.llcomp ℂ V V W).flip A)
    ((LinearMap.llcomp ℂ V V W).flip (C.bilAdjoint C A)) (C.pre_adjoint D A) hs g

end BMSZ.ClassicalSpace
