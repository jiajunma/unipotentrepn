import CombUnipotent.Orbit.FormClassification

/-! # A J-isometry on subspaces of equal dimension in the positive metric -/

noncomputable section

namespace BMSZ
open Module LinearMap Orbit Orbit.Hermitian

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {P : Submodule ℂ V} {Q : Submodule ℂ W}

namespace ClassicalSpace

/-- Replace B by B(L·,·). This is compact, with the same J and positive metric. -/
def compactForm (C : ClassicalSpace V) : ClassicalSpace V where
  ε := C.ε * C.d
  d := 1
  ε_sq := by rw [mul_mul_mul_comm,C.ε_sq,C.d_sq,one_mul]
  d_sq := one_mul _
  B := LinearMap.comp C.B C.L
  J := C.J
  L := LinearMap.id
  B_swap x y := by
    change C.B (C.L y) x = C.ε * C.d * C.B (C.L x) y
    rw [C.L_move y x,C.B_swap (C.L x) y]; ring
  J_sq x := by rw [mul_one]; exact C.J_sq x
  L_sq x := (one_smul ℂ x).symm
  B_J x y := by
    change C.B (C.L (C.J x)) (C.J y) = _
    rw [← C.comm,C.B_J]; rfl
  B_L _ _ := rfl
  comm _ := rfl
  pos := C.pos

theorem compact_metric (C : ClassicalSpace V) (x y : V) : C.compactForm.h x y = C.h x y := rfl

theorem compact_adapted (hp : Stable C.J P) : Adapted C.compactForm P :=
  ⟨hp,fun _ hx ↦ hx⟩

theorem positive_signature [FiniteDimensional ℂ V] (C : ClassicalSpace V) (hd : C.d = 1)
    (hl : ∀ x, C.L x = x) : C.gradingSignature = (finrank ℂ V,0) := by
  have he : Module.End.eigenspace C.S 1 = ⊤ := by
    ext x
    simp [S_apply,phase,hd,hl]
  have hp : C.gradingSignature.1 = finrank ℂ V := by
    change finrank ℂ (Module.End.eigenspace C.S 1) = _
    rw [he,finrank_top]
  have hh := C.gradingSignature_sum
  exact Prod.ext hp (by dsimp; omega)

theorem h_L (C : ClassicalSpace V) (x y : V) : C.h (C.L x) (C.L y) = C.h x y := by
  rw [h,h,C.comm,C.B_L]

end ClassicalSpace

namespace Orbit
open ClassicalSpace

/-- Isometric for h, requiring only J-stability, even when the restricted
bilinear forms are identically zero. -/
structure MetricIso (C : ClassicalSpace V) (D : ClassicalSpace W)
    {P : Submodule ℂ V} {Q : Submodule ℂ W} (e : P ≃ₗ[ℂ] Q) : Prop where
  real : ∀ x : P, ∀ hx : C.J x ∈ P, D.J (e x) = (e ⟨_,hx⟩).val
  metric : ∀ x y : P, D.h (e x) (e y) = C.h x y

theorem MetricIso.exists_of_dim [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hp : Stable C.J P) (hq : Stable D.J Q) (he : C.ε * C.d = D.ε * D.d)
    (hd : finrank ℂ P = finrank ℂ Q) : ∃ e : P ≃ₗ[ℂ] Q, MetricIso C D e := by
  let A := (compact_adapted hp).space
  let B := (compact_adapted hq).space
  have hz : A.gradingSignature = B.gradingSignature := by
    rw [A.positive_signature rfl (fun _ ↦ rfl),B.positive_signature rfl (fun _ ↦ rfl),hd]
  obtain ⟨e,h⟩ := (cartan_classification (C := A) (D := B) he rfl).mpr hz
  exact ⟨e,⟨fun x _ ↦ congrArg Subtype.val (h.real x),h.metric⟩⟩

end Orbit
end BMSZ
