import CombUnipotent.Classical.HoweTrace

/-!
# Exchange of the two members of a Howe pair

Use the underlying space of (6.1) as the model for the reversed signature.
With this identification the map on Hom in (6.3) is the bilinear adjoint.
It simultaneously preserves the corrected symplectic form, conjugation
and the chosen polarization.
-/

noncomputable section

open Complex
open scoped ComplexConjugate

namespace BMSZ.ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (C : ClassicalSpace V) (D : ClassicalSpace W)

/-- Reversing the signature by negating B and L together, as in (6.1). -/
def opposite : ClassicalSpace V where
  ε := C.ε
  d := C.d
  ε_sq := C.ε_sq
  d_sq := C.d_sq
  B := -C.B
  J := C.J
  L := -C.L
  B_swap x y := by simp only [LinearMap.neg_apply, C.B_swap x y, mul_neg]
  J_sq := C.J_sq
  L_sq x := by simp only [LinearMap.neg_apply, map_neg, neg_neg, C.L_sq]
  B_J x y := by simp only [LinearMap.neg_apply, C.B_J, map_neg]
  B_L x y := by simp only [LinearMap.neg_apply, map_neg, C.B_L, neg_neg]
  comm x := by simp only [LinearMap.neg_apply, map_neg, C.comm]
  pos x hx := by simpa only [LinearMap.neg_apply, map_neg, neg_neg] using C.pos x hx

theorem opposite_S (x : V) : C.opposite.S x = -C.S x := by
  rw [S_apply, S_apply]
  exact smul_neg (phase C.d)⁻¹ (C.L x)

theorem opposite_h (x y : V) : C.opposite.h x y = C.h x y := by
  change -C.B (-C.L x) (C.J y) = C.B (C.L x) (C.J y)
  rw [LinearMap.BilinForm.neg_left, neg_neg]

variable [FiniteDimensional ℂ V]

theorem bilAdjoint_homJ (f : V →ₗ[ℂ] W) :
    C.bilAdjoint D (C.homJ D f) = D.opposite.homJ C (C.bilAdjoint D f) := by
  change C.bilAdjoint D (C.homJ D f) = D.homJ C (C.bilAdjoint D f)
  ext y
  obtain ⟨v, rfl⟩ := D.J_surjective y
  apply C.form_ext_right
  intro x
  obtain ⟨u, rfl⟩ := C.J_surjective x
  rw [C.bilAdjoint_spec, C.homJ_apply_J, D.homJ_apply_J, D.B_J, C.B_J, C.bilAdjoint_spec]

theorem bilAdjoint_homL (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    C.bilAdjoint D (C.homL D f) = D.opposite.homL C (C.bilAdjoint D f) := by
  ext y
  apply C.form_ext_right
  intro x
  rw [C.bilAdjoint_spec, homL_apply, homL_apply, D.L_move, ← C.bilAdjoint_spec,
    C.L_move, hd.d_eq, ← mul_assoc, neg_mul, C.d_sq, neg_one_mul]
  change _ = C.B x (C.L (C.bilAdjoint D f (-D.L y)))
  rw [map_neg, map_neg, map_neg]

theorem bilAdjoint_mem_opposite_iff (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    C.bilAdjoint D f ∈ D.opposite.polarization C ↔ f ∈ C.polarization D := by
  have hr : D.opposite.IsHoweDual C := ⟨hd.symm.ε_eq, hd.symm.d_eq⟩
  rw [D.opposite.mem_polarization_iff C hr, C.mem_polarization_iff_adjoint D hd]
  simp only [opposite_S, map_neg, neg_neg]

variable [FiniteDimensional ℂ W]

theorem opposite_bilAdjoint_bilAdjoint (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    D.opposite.bilAdjoint C (C.bilAdjoint D f) = f := by
  symm
  apply D.opposite.bilAdjoint_unique
  intro y x
  exact C.bilAdjoint_spec_left D hd f y x

/-- The linear isomorphism on Hom underlying (6.3). -/
def swapEquiv (hd : C.IsHoweDual D) : (V →ₗ[ℂ] W) ≃ₗ[ℂ] (W →ₗ[ℂ] V) where
  __ := C.bilAdjoint D
  invFun := fun g ↦ -D.bilAdjoint C g
  left_inv f := by
    change -D.bilAdjoint C (C.bilAdjoint D f) = f
    rw [C.bilAdjoint_bilAdjoint D hd, neg_neg]
  right_inv g := by
    change C.bilAdjoint D (-D.bilAdjoint C g) = g
    rw [map_neg, D.bilAdjoint_bilAdjoint C hd.symm, neg_neg]

/-- The reversal in (6.3) fixes the central coordinate. The sign change of d
is essential here, since the unsigned pairing is negated under reversal. -/
theorem swapEquiv_homB (hd : C.IsHoweDual D) (f g : V →ₗ[ℂ] W) :
    D.opposite.homB C (C.swapEquiv D hd f) (C.swapEquiv D hd g) = C.homB D f g := by
  change D.opposite.homB C (C.bilAdjoint D f) (C.bilAdjoint D g) = _
  rw [homB_apply, C.opposite_bilAdjoint_bilAdjoint D hd, LinearMap.trace_comp_comm']
  change D.d * _ = _
  rw [hd.d_eq, neg_mul, ← C.homB_apply, C.homB_swap D hd f g, neg_neg]

end BMSZ.ClassicalSpace
