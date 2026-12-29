import CombUnipotent.Howe.HilbertAdjoint

/-!
# A complex linear model of the second dense image

Under the Riesz anti-isometry the conjugate-linear realization becomes
linear. The underlying real isometry intertwines strong derivatives.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.OpenCell.Closure
open scoped Classical InnerProductSpace ComplexConjugate

variable {G Q H : Type} [Group G] [NormedAddCommGroup Q]
  [InnerProductSpace ℂ Q] [CompleteSpace Q]

open InnerProductSpace

variable (Q) in
@[instance_reducible]
def dualHilbert : InnerProductSpace ℂ (StrongDual ℂ Q) where
  inner x y := ⟪(toDual ℂ Q).symm y,(toDual ℂ Q).symm x⟫_ℂ
  norm_sq_eq_re_inner x := by
    simpa only [LinearIsometryEquiv.norm_map] using
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) ((toDual ℂ Q).symm x)
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left x y z := by rw [map_add,inner_add_right]
  smul_left x y c := by rw [map_smulₛₗ,inner_smul_right]

def toReal {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] (e : Q ≃ₗᵢ⋆[ℂ] H) :
    Q →L[ℝ] H where
  toFun := e
  map_add' := map_add e
  map_smul' r x := by
    change e (r • x) = r • e x
    rw [← Complex.coe_smul,← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal]
  cont := e.continuous

variable (U : G →* (Q →L[ℂ] Q))

def transpose : G →* (StrongDual ℂ Q →L[ℂ] StrongDual ℂ Q) where
  toFun g := (ContinuousLinearMap.compL ℂ Q Q ℂ).flip (U g⁻¹)
  map_one' := by ext x y;rw [inv_one,map_one];rfl
  map_mul' g k := by ext x y;rw [mul_inv_rev,map_mul];rfl

theorem transpose_eq (g : G) (y : Q) :
    transpose U g (toDual ℂ Q y) = toDual ℂ Q (inverseAdjoint U g y) := by
  ext x
  exact (adjoint_form U g y x).symm

attribute [local instance] dualHilbert

theorem dual_vectors {ι : Type} (p : ι → ℝ → G) (x : Q) :
    SmoothVector (transpose U) p (toDual ℂ Q x) ↔ SmoothVector (inverseAdjoint U) p x := by
  constructor
  · intro h
    have he (g y) : toReal (toDual ℂ Q).symm (transpose U g y) =
        inverseAdjoint U g (toReal (toDual ℂ Q).symm y) := by
      obtain ⟨z,rfl⟩ := (toDual ℂ Q).surjective y
      change (toDual ℂ Q).symm _ = inverseAdjoint U g ((toDual ℂ Q).symm _)
      rw [transpose_eq,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]
    have k := h.map _ _ _ he
    change SmoothVector _ _ ((toDual ℂ Q).symm (toDual ℂ Q x)) at k
    rwa [LinearIsometryEquiv.symm_apply_apply] at k
  intro h
  exact h.map _ _ (toReal (toDual ℂ Q)) (fun g y ↦ (transpose_eq U g y).symm)

end BMSZ.Howe.HilbertOrbit
