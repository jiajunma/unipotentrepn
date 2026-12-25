import CombUnipotent.Orbit.ResidualForm

/-! # Changing coordinates on a real classical space -/

noncomputable section

namespace BMSZ.ClassicalSpace
open Module LinearMap Orbit

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {A : ClassicalSpace U} {C : ClassicalSpace V}
  {D : ClassicalSpace W} {e : V ≃ₗ[ℂ] W} {f : U ≃ₗ[ℂ] V}

/-- A complex-linear isometry compatible with the real structure.
This relation allows a change of the maximal compact subgroup. -/
structure Preserves (C : ClassicalSpace V) (D : ClassicalSpace W) (e : V ≃ₗ[ℂ] W) : Prop where
  eps : C.ε = D.ε
  dot : C.d = D.d
  form : ∀ x y, D.B (e x) (e y) = C.B x y
  real : ∀ x, D.J (e x) = e (C.J x)

namespace Preserves

theorem refl (C : ClassicalSpace V) : Preserves C C (LinearEquiv.refl ℂ V) :=
  ⟨rfl,rfl,fun _ _ ↦ rfl,fun _ ↦ rfl⟩

theorem symm (h : Preserves C D e) : Preserves D C e.symm := by
  refine ⟨h.eps.symm,h.dot.symm,fun x y ↦ ?_,fun x ↦ ?_⟩
  · rw [← h.form,e.apply_symm_apply,e.apply_symm_apply]
  · apply e.injective; rw [← h.real,e.apply_symm_apply,e.apply_symm_apply]

theorem trans (h : Preserves A C f) (k : Preserves C D e) : Preserves A D (f.trans e) := by
  refine ⟨h.eps.trans k.eps,h.dot.trans k.dot,fun x y ↦ ?_,fun x ↦ ?_⟩
  · rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,k.form,h.form]
  · rw [LinearEquiv.trans_apply,k.real,h.real]; rfl

theorem group {g : V ≃ₗ[ℂ] V} (h : Preserves C C g) : g ∈ C.realGroup :=
  ⟨h.form,h.real⟩

theorem signature [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (h : Preserves C D e) :
    C.gradingSignature = D.gradingSignature := by
  apply C.gradingSignature_eq_of_isometry D e
  intro x; rw [H,H,h.real,h.form,h.dot]

theorem map {P : Submodule ℂ V} (h : Preserves C D e) (hp : Isotropic C P) :
    Isotropic D (P.map e.toLinearMap) := by
  refine ⟨Intertwines.image h.real hp.real,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (h.form x y).trans (hp.null _ hx _ hy)

end Preserves

def rebase (D : ClassicalSpace W) (e : V ≃ₗ[ℂ] W) : ClassicalSpace V where
  ε := D.ε
  d := D.d
  ε_sq := D.ε_sq
  d_sq := D.d_sq
  B := BilinForm.comp D.B e.toLinearMap e.toLinearMap
  J := e.symm.toLinearMap.comp (D.J.comp e.toLinearMap)
  L := e.symm.toLinearMap.comp (D.L.comp e.toLinearMap)
  B_swap x y := D.B_swap (e x) (e y)
  J_sq x := by
    change e.symm (D.J (e (e.symm (D.J (e x))))) = _
    rw [e.apply_symm_apply,D.J_sq,map_smul,e.symm_apply_apply]
  L_sq x := by
    change e.symm (D.L (e (e.symm (D.L (e x))))) = _
    rw [e.apply_symm_apply,D.L_sq,map_smul,e.symm_apply_apply]
  B_J x y := by
    change D.B (e (e.symm (D.J (e x)))) (e (e.symm (D.J (e y)))) = _
    rw [e.apply_symm_apply,e.apply_symm_apply,D.B_J]; rfl
  B_L x y := by
    change D.B (e (e.symm (D.L (e x)))) (e (e.symm (D.L (e y)))) = _
    rw [e.apply_symm_apply,e.apply_symm_apply,D.B_L]; rfl
  comm x := by
    change e.symm (D.J (e (e.symm (D.L (e x))))) = e.symm (D.L (e (e.symm (D.J (e x)))))
    rw [e.apply_symm_apply,e.apply_symm_apply,D.comm]
  pos x hx := by
    change 0 < (D.B (e (e.symm (D.L (e x)))) (e (e.symm (D.J (e x))))).re
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact D.pos _ (e.map_ne_zero_iff.mpr hx)

theorem rebase_preserves (D : ClassicalSpace W) (e : V ≃ₗ[ℂ] W) :
    Preserves (D.rebase e) D e :=
  ⟨rfl,rfl,fun _ _ ↦ rfl,fun _ ↦ (e.apply_symm_apply _).symm⟩

theorem rebase_L (D : ClassicalSpace W) (e : V ≃ₗ[ℂ] W) (x : V) :
    D.L (e x) = e ((D.rebase e).L x) := (e.apply_symm_apply _).symm

end BMSZ.ClassicalSpace
