import CombUnipotent.Analysis.QuotientDualRestriction

/-! # A single smooth tensor identification for the oscillator and its dual -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open scoped InnerProductSpace

namespace TensorIdentification
variable {l m n : ℕ}

def conjugation : Model l →L⋆[ℂ] Model l where
  toFun := bar
  map_add' := map_add bar
  map_smul' := bar_smul
  cont := bar.continuous

abbrev Product (l m : ℕ) := CompletedTensor (Model l) (Model m)

def flip : Product l m →L⋆[ℂ] Product l m :=
  CompletedTensor.conjMap conjugation conjugation

@[simp] theorem flip_pure (x : Model l) (y : Model m) :
    flip (pureTensor x y) = pureTensor (bar x) (bar y) :=
  CompletedTensor.conjMap_pure _ _ _ _

@[simp] theorem flip_flip (x : Product l m) : flip (flip x) = x :=
  DFunLike.congr_fun (CompletedTensor.ext (flip.comp flip) (ContinuousLinearMap.id ℂ _)
    (fun _ _ ↦ by simp)) x

variable (e : Product l m ≃L[ℂ] Model n)

def dual : Product l m ≃L[ℂ] Model n where
  toFun x := bar (e (flip x))
  invFun y := flip (e.symm (bar y))
  left_inv x := by simp
  right_inv y := by simp
  map_add' := by intros; simp
  map_smul' := by intros; simp [map_smulₛₗ,bar_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem bar_dual (x) : bar (dual e x) = e (flip x) := bar_bar _

theorem cross (a b : Model l →ₗ[ℂ] Model n) (z : ℂ)
    (h : ∀ x, pairing (a x) (b x) = z * pairing x x) (x u) :
    pairing (a x) (b u) = z * pairing x u := by
  have h₁ := h (x+u)
  have h₂ := h (x+Complex.I • u)
  have hx := h x
  have hu := h u
  simp only [pairing_wave,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_I] at *
  linear_combination h₁ / 2 + Complex.I / 2 * h₂ - (1 + Complex.I) / 2 * hx -
    (1 - Complex.I^3) / 2 * hu -
    (⟪wave (b x),wave (a u)⟫_ℂ - z * ⟪wave x,wave u⟫_ℂ -
      ⟪wave (b u),wave (a x)⟫_ℂ + z * ⟪wave u,wave x⟫_ℂ) / 2 * Complex.I_sq

/-- Polarize twice. The isometry input need only be stated on pure tensors. -/
theorem product_pairing
    (hn : ∀ x y, ‖wave (e (pureTensor x y))‖ = ‖wave x‖ * ‖wave y‖)
    (x : Model l) (y : Model m) (u v) :
    pairing (e (pureTensor x y)) (e (pureTensor u v)) = pairing x u * pairing y v := by
  have h (y : Model m) (x u) : pairing (e (pureTensor x y)) (e (pureTensor u y)) =
      pairing y y * pairing x u := by
    apply cross (e.toLinearEquiv.toLinearMap.comp (CompletedTensor.pure.flip y))
      (e.toLinearEquiv.toLinearMap.comp (CompletedTensor.pure.flip y))
    intro z
    change pairing (e (pureTensor z y)) (e (pureTensor z y)) = _
    simp only [pairing_wave,inner_self_eq_norm_sq_to_K,hn,RCLike.ofReal_mul]
    ring
  apply cross (e.toLinearEquiv.toLinearMap.comp (CompletedTensor.pure x))
    (e.toLinearEquiv.toLinearMap.comp (CompletedTensor.pure u))
  exact fun z ↦ (h z x u).trans (mul_comm _ _)

end TensorIdentification
end BMSZ.Analysis.Heisenberg
