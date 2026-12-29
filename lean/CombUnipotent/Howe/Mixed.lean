import CombUnipotent.Howe.Rectangular

/-!
# Commutation of the two mixed parts

Bilinear adjunction exchanges the compact factors and negates the
eigenvalue on reversing the unmodified classical spaces. Consequently
the two centralizer actions on a single phase are left and right
multiplications. This also works when one signature block vanishes.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {T : End ℂ (V →ₗ[ℂ] W)}

theorem rectangular_post (h : Centralizes (D.postHowe V) T) (hd : C.IsHoweDual D) (z : ℂ) :
    ∃ B : End ℂ V, ∀ f, C.homL D f = z • f → T f = f.comp B := by
  let e := C.swapEquiv D hd
  let U := e.toLinearMap.comp (T.comp e.symm.toLinearMap)
  have hu (f : V →ₗ[ℂ] W) : U (e f) = e (T f) := by
    change e (T (e.symm (e f))) = _
    rw [e.symm_apply_apply]
  have hc : Centralizes (D.preHowe V) U := by
    rintro _ ⟨k, rfl⟩ g
    obtain ⟨f, rfl⟩ := e.surjective g
    let a := howeAction ((1 : V ≃ₗ[ℂ] V), k.val)
    let b := howeAction (k.val, (1 : V ≃ₗ[ℂ] V))
    have h₁ (x : V →ₗ[ℂ] W) : e (a x) = b (e x) :=
      C.bilAdjoint_howeAction D C.isometryGroup.one_mem k.prop.1.1 x
    have h₂ : T (a f) = a (T f) := h a.toLinearMap ⟨k, rfl⟩ f
    change U (b (e f)) = b (U (e f))
    rw [← h₁, hu, hu, h₂, h₁]
  obtain ⟨A, ha⟩ := rectangular_pre hc hd.symm (-z)
  refine ⟨C.bilAdjoint C A, fun f hf ↦ ?_⟩
  have he : D.homL C (e f) = -z • e f := by
    have he := C.bilAdjoint_homL D hd f
    rw [hf, map_smul] at he
    have em (g : W →ₗ[ℂ] V) : D.opposite.homL C g = -(D.homL C g) := by
      ext y
      change C.L (g (-D.L y)) = -C.L (g (D.L y))
      rw [map_neg, map_neg]
    rw [em] at he
    change z • e f = -(D.homL C (e f)) at he
    rw [neg_smul, he, neg_neg]
  have ht := ha (e f) he
  rw [hu] at ht
  change C.bilAdjoint D (T f) = A.comp (C.bilAdjoint D f) at ht
  ext x
  apply D.form_ext_right
  intro y
  apply neg_injective
  rw [← C.bilAdjoint_spec_left D hd, LinearMap.comp_apply, ← C.bilAdjoint_spec_left D hd,
    C.bilAdjoint_spec C, ht, LinearMap.comp_apply]

end BMSZ.ClassicalSpace

namespace BMSZ.Howe
open Module ClassicalSpace

theorem mixed_commute {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {C : ClassicalSpace V} {D : ClassicalSpace W} (hd : C.IsHoweDual D)
    {T U : End ℂ (V →ₗ[ℂ] W)} (hT : Centralizes (C.preHowe W) T)
    (hU : Centralizes (D.postHowe V) U) {z : ℂ}
    (t : ∀ f, C.homL D f = z • f → C.homL D (T f) = z • T f)
    (u : ∀ f, C.homL D f = z • f → C.homL D (U f) = z • U f)
    (f : V →ₗ[ℂ] W) (hf : C.homL D f = z • f) : T (U f) = U (T f) := by
  obtain ⟨a, ha⟩ := rectangular_pre hT hd z
  obtain ⟨b, hb⟩ := rectangular_post hU hd z
  rw [ha _ (u f hf), hb _ (t f hf), ha _ hf, hb _ hf]
  rfl

end BMSZ.Howe
