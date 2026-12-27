import CombUnipotent.Fock.CovariantSignature

/-! # The conjugation automorphism in every signature -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

namespace Signature

open Matrix
open scoped ComplexConjugate

variable {g : GroupLabel}

theorem phase_conjugate {A : Sq g} {z : ℂ} (h : Phase g A z) :
    Phase g (A.map (starRingEnd ℂ)) (conj z) := by
  unfold Phase at h ⊢
  split at h <;> rename_i he
  · rw [ite_eq_left he,← map_pow,h]
    exact (starRingEnd ℂ).map_det A
  · rw [ite_eq_right he,h,map_one]

def opposite (x : group g) : group g :=
  ⟨(Units.map (starRingEnd ℂ).mapMatrix.toMonoidHom x.val.1,
     Units.map (starRingEnd ℂ).toMonoidHom x.val.2),
    conjugate_preserves x.property.1,phase_conjugate x.property.2⟩

theorem projection_opposite (x : group g) :
    projection g (opposite x) = (projection g x).map (starRingEnd ℂ) := rfl

theorem scalar_opposite (x : group g) : scalar g (opposite x) = conj (scalar g x) := rfl

theorem opposite_twice (x : group g) : opposite (opposite x) = x := by
  apply group_ext
  · rw [projection_opposite,projection_opposite]
    ext i j
    simp
  · rw [scalar_opposite,scalar_opposite,starRingEnd_self_apply]

def involution (g : GroupLabel) : group g ≃* group g where
  toFun := opposite
  invFun := opposite
  left_inv := opposite_twice
  right_inv := opposite_twice
  map_mul' := by
    intro x y
    apply group_ext
    · rw [projection_opposite,map_mul,Matrix.map_mul,map_mul,projection_opposite,projection_opposite]
    · rw [scalar_opposite,map_mul,map_mul,map_mul,scalar_opposite,scalar_opposite]

theorem deck {x : group g} (h : projection g x = 1) : involution g x = x := by
  apply group_ext
  · change (projection g x).map (starRingEnd ℂ) = _
    rw [h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · change conj (scalar g x) = scalar g x
    have hs := phase_eq x
    unfold Phase at hs
    split at hs
    · rw [h,Matrix.det_one,sq_eq_one_iff] at hs
      rcases hs with hs|hs <;> simp [hs]
    · rw [hs,map_one]

theorem involution_mulVec (x : group g) (v : V g) :
    projection g (involution g x) *ᵥ v =
      conj ∘ (projection g x *ᵥ (conj ∘ v)) := by
  funext i
  change ((projection g x).map (starRingEnd ℂ) *ᵥ v) i = _
  simp only [Function.comp_apply,RingHom.map_mulVec]
  have hv : (starRingEnd ℂ) ∘ conj ∘ v = v := by funext j; simp
  rw [hv]

end Signature

end BMSZ.UnitaryFock.Covariant
