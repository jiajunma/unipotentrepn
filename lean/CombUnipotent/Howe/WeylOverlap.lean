import CombUnipotent.Howe.WeylInside

/-!
# The two oscillator images in an ambient algebra

For each side only membership of its moment operators and their
commutators are needed. This version applies to representations
on infinite-dimensional spaces.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe BMSZ.AC.Isometry
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable (hd : C.IsHoweDual D) {A : Type} [Ring A] [Algebra ℂ A] [Nontrivial A]
  (a : CCR (C.homB D) A)

include hd in
theorem post_image (ω : D.g → A) (h : ∀ Y, ω Y ∈ a.algebra)
    (hω : ∀ Y, a.moves (ω Y) (D.postLie V Y)) :
    a.fixedInside ((positive C).preHowe W) = Algebra.adjoin ℂ (Set.range ω) :=
  a.fixedInside_eq ω h
    (C.post_fixed D hd a.restrict a.restrict_full _
      fun Y ↦ a.restricted_moves (hω Y) (h Y))

include hd in
theorem pre_image (ω : C.g → A) (h : ∀ Y, ω Y ∈ a.algebra)
    (hω : ∀ Y, a.moves (ω Y) (C.preLie W Y)) :
    a.fixedInside ((positive D).postHowe V) = Algebra.adjoin ℂ (Set.range ω) :=
  a.fixedInside_eq ω h
    (C.pre_fixed D hd a.restrict a.restrict_full _
      fun Y ↦ a.restricted_moves (hω Y) (h Y))

include hd in
theorem joint_image (ω : C.g → A) (ω' : D.g → A)
    (h : ∀ Y, ω Y ∈ a.algebra) (h' : ∀ Y, ω' Y ∈ a.algebra)
    (hω : ∀ Y, a.moves (ω Y) (C.preLie W Y)) (hω' : ∀ Y, a.moves (ω' Y) (D.postLie V Y)) :
    a.fixedInside ((positive D).postHowe V ∪ (positive C).preHowe W) =
      Algebra.adjoin ℂ (Set.range ω) ⊓ Algebra.adjoin ℂ (Set.range ω') := by
  rw [← C.pre_image D hd a ω h hω,← C.post_image D hd a ω' h' hω']
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v,fun g e ↦ hv g (.inl e),rfl⟩,⟨v,fun g e ↦ hv g (.inr e),rfl⟩⟩
  rintro _ ⟨⟨v,hv,rfl⟩,⟨w,hw,e⟩⟩
  have : w = v := Subtype.ext e
  subst w
  refine ⟨v,?_,rfl⟩
  rintro g (hg|hg)
  · exact hv g hg
  · exact hw g hg

end BMSZ.ClassicalSpace
