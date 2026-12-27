import CombUnipotent.Cartans.RealMatrixSpMarked

/-! # Conjugation of actual symplectic subgroups and lifted characters -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeSpModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum Standard CartanSp CartanSp.Langlands
variable {t k n : ℕ} {A B G : Type} [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {m : Bool}

variable {e : B ⊕ G ≃ Axis t k A} {o : Axis t k A ≃ Fin n}

namespace Marked
variable (x y : Marked C m e o) {f : V ≃ₗ[ℂ] V} {g : N t k A}

theorem character_test
    (hc : Carries (x.place.through y.place f) (onLines (includeNormal g))) :
    x.sameCharacter y f ↔ ∀ ν, y.param.family.atWeight ν =
      (x.param.family.atWeight ν).comp (Meta.pullUp g) := by
  have he (b : y.cover) :
      Meta.aboveEquiv x.place (Meta.pullAbove x.place y.place g b) =
      Meta.pullUp g (Meta.aboveEquiv y.place b) :=
    MulEquiv.apply_symm_apply _ _
  constructor
  · intro h ν
    apply MonoidHom.ext
    intro z
    obtain ⟨b,rfl⟩ := (Meta.aboveEquiv y.place).surjective z
    obtain ⟨hf,hs⟩ := (Meta.transport x.place y.place g hc _ b).mpr rfl
    exact (h ν _ b hf hs).trans (congrArg (x.param.family.atWeight ν) (he b))
  · intro h ν a b hf hs
    have ha := (Meta.transport x.place y.place g hc a b).mp ⟨hf,hs⟩
    subst a
    change y.param.family.atWeight ν (Meta.aboveEquiv y.place b) =
      x.param.family.atWeight ν (Meta.aboveEquiv x.place _)
    rw [he,h]
    rfl

theorem related_iff (hf : Sends C f x.group y.group)
    (hc : Carries (x.place.through y.place f) (onLines (includeNormal g))) :
    x.relatedBy y f ↔ Conjugate g x.param y.param := by
  rw [relatedBy,and_iff_right hf,x.character_test y hc,
    (FiniteWeyl.sp t k A).labelled x.place y.place _ _ (w := g) hc]
  rfl

theorem related_equiv :
    x.Related y ↔ point x.param = point y.param := by
  rw [eq_comm (a := point x.param),same (fromSpace_covariant _)]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg,_⟩ := (FiniteWeyl.sp t k A).read x.place y.place hf.1
    exact ⟨g,(x.related_iff y hf.1 (g := g) hg).mp hf⟩
  · rintro ⟨g,hg⟩
    obtain ⟨f,hf,_,hc⟩ := Meta.compact_rep x.place y.place g
    exact ⟨f,(x.related_iff y hf hc).mpr hg⟩
end Marked

end BMSZ.Counting.RealMatrix.TypeSpModel
