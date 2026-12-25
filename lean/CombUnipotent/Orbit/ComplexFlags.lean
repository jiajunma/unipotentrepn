import CombUnipotent.Orbit.CompactReal

/-! # The complex isometry group on isotropic subspaces, Counting Lemma 2.17 -/

noncomputable section

namespace BMSZ.ClassicalSpace.Null
open Module LinearMap Orbit
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {P : Submodule ℂ V} {Q : Submodule ℂ W}

theorem cross (hp : C.Null P) (x y : P) : C.compactReal.h x (C.compactReal.J y) = 0 := by
  rw [ClassicalSpace.h,compactReal_JJ,BilinForm.smul_right]
  exact mul_eq_zero_of_right _ (hp _ x.prop _ y.prop)

theorem pair (hp : C.Null P) (x y z w : P) :
    C.compactReal.h (x.val + C.compactReal.J y) (z.val + C.compactReal.J w) =
      C.h x z + conj (C.h y w) := by
  rw [FormGraph.add_both,hp.cross,← C.compactReal.h_conj z (C.compactReal.J y),hp.cross,h_J,
    compactReal_metric,compactReal_metric]
  simp

/-- Close the prescribed correspondence under the two auxiliary
compact real structures. -/
def graph (C : ClassicalSpace V) (D : ClassicalSpace W) (e : P ≃ₗ[ℂ] Q) :
    Submodule ℂ (V × W) where
  carrier := {p | ∃ x y : P, (x.val + C.compactReal.J y,(e x).val + D.compactReal.J (e y)) = p}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,y,rfl⟩ ⟨z,w,rfl⟩
    exact ⟨x+z,y+w,by ext <;> simp <;> abel⟩
  smul_mem' := by
    rintro a _ ⟨x,y,rfl⟩
    exact ⟨a • x,conj a • y,by ext <;> simp [smul_add]⟩

theorem matching (hp : C.Null P) (hq : D.Null Q) (he : C.ε = D.ε)
    {e : P ≃ₗ[ℂ] Q} (hm : ∀ x y : P, D.h (e x) (e y) = C.h x y) :
    FormGraph C.compactReal D.compactReal (graph C D e) := by
  refine ⟨he,rfl,?_,fun _ h ↦ h,?_⟩
  · rintro _ ⟨x,y,rfl⟩
    refine ⟨C.ε • y,x,?_⟩
    simp [compactReal_JJ,he,add_comm]
  · rintro _ ⟨x,y,rfl⟩ _ ⟨z,w,rfl⟩
    simp only [hp.pair,hq.pair,hm]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem extend (hp : C.Null P) (hq : D.Null Q) (he : C.ε = D.ε)
    (hd : finrank ℂ V = finrank ℂ W) {e : P ≃ₗ[ℂ] Q}
    (hm : ∀ x y : P, D.h (e x) (e y) = C.h x y) :
    ∃ f : V ≃ₗ[ℂ] W, (∀ x y, D.B (f x) (f y) = C.B x y) ∧ ∀ x : P, f x = e x := by
  obtain ⟨f,hf,h⟩ := (hp.matching hq he hm).extend (by
    rw [compactReal_signature,compactReal_signature,hd])
  refine ⟨f,hf.form,fun x ↦ ?_⟩
  exact h (x.val,(e x).val) ⟨x,0,by simp⟩

theorem conjugate {R : Submodule ℂ V} (hp : C.Null P) (hr : C.Null R)
    (hk : finrank ℂ P = finrank ℂ R) :
    ∃ f : V ≃ₗ[ℂ] V, f ∈ C.isometryGroup ∧ P.map f.toLinearMap = R := by
  obtain ⟨e,hm⟩ := C.unitary_match C hk
  obtain ⟨f,hf,heq⟩ := hp.extend hr rfl rfl hm
  refine ⟨f,hf,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (show f x = _ from heq ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).prop
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x,x.prop,(heq x).trans (congrArg Subtype.val hx)⟩

end BMSZ.ClassicalSpace.Null
