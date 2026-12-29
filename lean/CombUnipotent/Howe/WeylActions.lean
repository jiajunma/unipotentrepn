import CombUnipotent.Howe.WeylSkew

/-!
# The two fixed algebras on the Howe space

The left action differentiates to postcomposition. The right
action differentiates to minus precomposition, due to the inverse
in the action on Hom. Both assertions allow zero dimensions.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe BMSZ.AC.Isometry
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

def postLie (V : Type) [AddCommGroup V] [Module ℂ V] (A : D.g) :
    End ℂ (V →ₗ[ℂ] W) :=
  LinearMap.llcomp ℂ V W W A.val

def preLie (W : Type) [AddCommGroup W] [Module ℂ W] (A : C.g) :
    End ℂ (V →ₗ[ℂ] W) :=
  -(LinearMap.llcomp ℂ V V W).flip A.val

variable (hd : C.IsHoweDual D) {A : Type} [Ring A] [Algebra ℂ A] [Nontrivial A]
  (a : CCR (C.homB D) A)

include hd in
theorem post_fixed (full : a.algebra = ⊤) (ω : D.g → A)
    (hω : ∀ Y, a.moves (ω Y) (D.postLie V Y)) :
    a.fixed ((positive C).preHowe W) = Algebra.adjoin ℂ (Set.range ω) := by
  refine a.invariant_algebra (H := C.howeSpace D hd) _ (D.postLie V) ω full
    (C.pre_positive_preserves D) (C.pre_positive_invariants D hd) ?_ ?_ hω
  · rintro y _ ⟨k,rfl⟩ f
    rfl
  intro T h hs
  obtain ⟨Y,hY⟩ := C.full_skew_post D hd h hs
  exact ⟨Y,LinearMap.ext fun f ↦ (hY f).symm⟩

include hd in
theorem pre_fixed (full : a.algebra = ⊤) (ω : C.g → A)
    (hω : ∀ Y, a.moves (ω Y) (C.preLie W Y)) :
    a.fixed ((positive D).postHowe V) = Algebra.adjoin ℂ (Set.range ω) := by
  refine a.invariant_algebra (H := C.howeSpace D hd) _ (C.preLie W) ω full
    (C.post_positive_preserves D) (C.post_positive_invariants D hd) ?_ ?_ hω
  · rintro y _ ⟨k,rfl⟩ f
    ext x
    change -(k.val (f (y.val x))) = k.val (-(f (y.val x)))
    rw [map_neg]
  intro T h hs
  obtain ⟨Y,hY⟩ := C.full_skew_pre D hd h hs
  refine ⟨-Y,LinearMap.ext fun f ↦ ?_⟩
  rw [hY]
  ext x
  change -(f (-(Y.val x))) = _
  rw [map_neg,neg_neg]
  rfl

end BMSZ.ClassicalSpace
