import CombUnipotent.Orbit.UnitaryMatch

/-! # The compact real structure of a complex bilinear space -/

noncomputable section

namespace BMSZ.ClassicalSpace
open Module LinearMap Orbit
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Keep B and its compact metric, replacing J by L⁻¹J. This auxiliary
choice of real form is only used to analyze the complex isometry group. -/
def compactReal (C : ClassicalSpace V) : ClassicalSpace V where
  ε := C.ε
  d := 1
  ε_sq := C.ε_sq
  d_sq := one_mul _
  B := C.B
  J := C.d • C.L.comp C.J
  L := LinearMap.id
  B_swap := C.B_swap
  J_sq x := by
    have hc : conj C.d = C.d := by rcases C.d_cases with h|h <;> simp [h]
    simp only [LinearMap.smul_apply,comp_apply,map_smulₛₗ,hc,C.comm,C.J_sq,C.L_sq,
      smul_smul]
    congr 1
    rcases C.d_cases with h|h <;> simp [h]
  L_sq x := (one_smul ℂ x).symm
  B_J x y := by
    simp only [LinearMap.smul_apply,comp_apply,BilinForm.smul_left,BilinForm.smul_right,
      C.B_L,C.B_J,← mul_assoc,C.d_sq,one_mul]
  B_L _ _ := rfl
  comm _ := rfl
  pos x hx := by
    change 0 < (C.B x (C.d • C.L (C.J x))).re
    rw [BilinForm.smul_right,← C.L_move]
    exact C.pos _ hx

theorem compactReal_metric (C : ClassicalSpace V) (x y : V) :
    C.compactReal.h x y = C.h x y := by
  change C.B x (C.d • C.L (C.J y)) = C.B (C.L x) (C.J y)
  rw [BilinForm.smul_right,C.L_move]

theorem compactReal_JJ (C : ClassicalSpace V) (x : V) :
    C.compactReal.J (C.compactReal.J x) = C.ε • x := by
  rw [J_sq,show C.compactReal.d = 1 by rfl,mul_one]; rfl

theorem compactReal_signature [FiniteDimensional ℂ V] (C : ClassicalSpace V) :
    C.compactReal.gradingSignature = (finrank ℂ V,0) :=
  C.compactReal.positive_signature rfl (fun _ ↦ rfl)

/-- In fixed dimension the symmetry sign determines the complex form. -/
theorem complex_match [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {C : ClassicalSpace V} {D : ClassicalSpace W} (he : C.ε = D.ε)
    (hd : finrank ℂ V = finrank ℂ W) :
    ∃ f : V ≃ₗ[ℂ] W, ∀ x y, D.B (f x) (f y) = C.B x y := by
  have hz : C.compactReal.gradingSignature = D.compactReal.gradingSignature := by
    rw [compactReal_signature,compactReal_signature,hd]
  obtain ⟨f,hf⟩ :=
    (cartan_classification (C := C.compactReal) (D := D.compactReal) he rfl).mpr hz
  exact ⟨f,hf.form⟩

end BMSZ.ClassicalSpace
