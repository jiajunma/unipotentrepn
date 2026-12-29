import CombUnipotent.Howe.WeylQuadratics
import CombUnipotent.Howe.Mixed

/-!
# Linear centralizers of the two compact forms

With trivial grading the one-block argument gives a single
endomorphism of the opposite factor. Bilinear adjunction exchanges
the two actions on the rectangle.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe BMSZ.AC.Isometry
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {T : End ℂ (V →ₗ[ℂ] W)}

omit [FiniteDimensional ℂ W] in
theorem full_rect_pre (h : Centralizes ((positive C).preHowe W) T) :
    ∃ A : End ℂ W, ∀ f, T f = A.comp f := by
  obtain ⟨A,hA⟩ := rectangular_block h 1 (one_mul _)
  refine ⟨A,fun f ↦ ?_⟩
  ext x
  have hs : (positive C).S x = x := by simp [S_apply,positive,phase]
  have he := hA f x
  rw [hs,one_smul,← two_smul ℂ,map_smul,map_smul,map_smul] at he
  exact smul_right_injective _ two_ne_zero he

theorem full_rect_post (hd : C.IsHoweDual D) (h : Centralizes ((positive D).postHowe V) T) :
    ∃ A : End ℂ V, ∀ f, T f = f.comp A := by
  let e := C.swapEquiv D hd
  let U := e.toLinearMap.comp (T.comp e.symm.toLinearMap)
  have hu (f : V →ₗ[ℂ] W) : U (e f) = e (T f) := by
    change e (T (e.symm (e f))) = _
    rw [e.symm_apply_apply]
  have hc : Centralizes ((positive D).preHowe V) U := by
    rintro _ ⟨k,rfl⟩ g
    obtain ⟨f,rfl⟩ := e.surjective g
    let a := howeAction ((1 : V ≃ₗ[ℂ] V), k.val)
    let b := howeAction (k.val, (1 : V ≃ₗ[ℂ] V))
    have h₁ (x : V →ₗ[ℂ] W) : e (a x) = b (e x) :=
      C.bilAdjoint_howeAction D C.isometryGroup.one_mem k.prop.1.1 x
    have h₂ : T (a f) = a (T f) := h a.toLinearMap ⟨k,rfl⟩ f
    change U (b (e f)) = b (U (e f))
    rw [← h₁,hu,hu,h₂,h₁]
  obtain ⟨A,ha⟩ := D.full_rect_pre hc
  refine ⟨C.bilAdjoint C A,fun f ↦ ?_⟩
  have ht := ha (e f)
  rw [hu] at ht
  change C.bilAdjoint D (T f) = A.comp (C.bilAdjoint D f) at ht
  ext x
  apply D.form_ext_right
  intro y
  apply neg_injective
  rw [← C.bilAdjoint_spec_left D hd,LinearMap.comp_apply,← C.bilAdjoint_spec_left D hd,
    C.bilAdjoint_spec C,ht,LinearMap.comp_apply]

end BMSZ.ClassicalSpace
