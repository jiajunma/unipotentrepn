import CombUnipotent.Cartans.RealMatrixSpMarkedClasses

/-! # Actual returning elements in the compact normalizer -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeSpModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum Standard CartanSp CartanSp.Langlands
variable {t k n : ℕ} {A B G : Type} [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {m : Bool}

variable {e : B ⊕ G ≃ Axis t k A} {o : Axis t k A ≃ Fin n}

variable (x : Marked C m e o)

open RealTorus (twice algebraic)

theorem character_cross (w : CartanSp.Cross B G) (ν : B ⊕ G → ℤ) :
    ∃ β, differentialAt (x.cross w).param ν - differentialAt x.param ν = twice β ∧
      ∀ h : x.cover, (x.cross w).character ν h =
        x.character ν h * algebraic β (x.place.torus h.val.1) := by
  obtain ⟨β,hβ,he⟩ := ((cross_iff w x.param (x.cross w).param).mpr rfl).2 ν
  refine ⟨β,hβ,fun h ↦ ?_⟩
  exact congrArg (fun f ↦ f (Meta.aboveEquiv x.place h)) he

variable (u : Stab x.param)

def returning : N t k A := conjugator (fromSpace_covariant o) x.param u

theorem returns_family : Conjugate (returning x u) (x.cross u.val).param x.param :=
  returns (fromSpace_covariant o) x.param u

theorem returning_matrix :
    ∃ f : V ≃ₗ[ℂ] V, (x.cross u.val).relatedBy x f ∧ f ∈ C.compactGroup ∧
      Carries (x.place.through x.place f) (onLines (includeNormal (returning x u))) := by
  obtain ⟨f,hf,hk,hc⟩ := Meta.compact_rep x.place x.place (returning x u)
  exact ⟨f,((x.cross u.val).related_iff x hf hc).mpr (returns_family x u),hk,hc⟩

theorem unique_return {f : V ≃ₗ[ℂ] V} (hf : (x.cross u.val).relatedBy x f) :
    Carries (x.place.through x.place f) (onLines (includeNormal (returning x u))) := by
  obtain ⟨g,hg,_⟩ := (FiniteWeyl.sp t k A).read x.place x.place hf.1
  have hh := ((x.cross u.val).related_iff x hf.1 (g := g) hg).mp hf
  have he : returning x u = g :=
    includeNormal_injective (mul_right_cancel ((returns_family x u).1.symm.trans hh.1))
  rw [he]
  exact hg

end BMSZ.Counting.RealMatrix.TypeSpModel
