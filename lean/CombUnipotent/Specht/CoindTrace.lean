import CombUnipotent.Specht.FourierSigns
import Mathlib.RepresentationTheory.Coinduced

/-! # A trace formula for finite coinduction along any homomorphism -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open LinearMap
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  (φ : H →* G) (ρ : Representation ℂ H V)

def evaluate (x : G) : coindV φ ρ →ₗ[ℂ] V where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype H]

/-- Extend one vector by averaging a delta function over the inducing group. -/
def insertAt (x : G) : V →ₗ[ℂ] coindV φ ρ where
  toFun v := ⟨fun y ↦ (Nat.card H : ℂ)⁻¹ • ∑ h, if φ h * x = y then ρ h v else 0,by
    intro k y
    dsimp only
    rw [map_smul,map_sum]
    refine congrArg ((Nat.card H : ℂ)⁻¹ • ·) ?_
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft k)
    intro h
    change _ = if φ (k*h) * x = φ k * y then ρ (k*h) v else 0
    rw [map_mul,mul_assoc,mul_right_inj,map_mul]
    split <;> simp⟩
  map_add' v w := by
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_add,Pi.add_apply,map_add,ite_add_zero,sum_add_distrib,smul_add]
  map_smul' c v := by
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_smul,Pi.smul_apply,map_smul,RingHom.id_apply]
    rw [smul_comm c]
    simp only [smul_sum,smul_ite,smul_zero]

variable [Fintype G]

theorem resolve (g : G) :
    coind φ ρ g = ∑ x, insertAt φ ρ x ∘ₗ evaluate φ ρ (x*g) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext y
  rw [LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  change f.val (y*g) = ∑ x : G, (Nat.card H : ℂ)⁻¹ •
    ∑ h, if φ h * x = y then ρ h (f.val (x*g)) else 0
  rw [← smul_sum,sum_comm]
  have h (k : H) : (∑ x : G, if φ k * x = y then ρ k (f.val (x*g)) else 0) =
      f.val (y*g) := by
    rw [sum_eq_single ((φ k)⁻¹ • y)]
    · rw [smul_eq_mul,mul_inv_cancel_left,ite_eq_left rfl,← f.prop k,← mul_assoc,
        mul_inv_cancel_left]
    · intro x _ hx
      exact ite_eq_right (fun he ↦ hx (by rw [smul_eq_mul,← he,inv_mul_cancel_left]))
    · simp
  simp_rw [h]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,← Nat.card_eq_fintype_card,
    inv_smul_smul₀ (OAI.Saxl.complex_card_ne_zero _)]

omit [Fintype G] in
theorem diagonal (g x : G) :
    evaluate φ ρ (x*g) ∘ₗ insertAt φ ρ x = (Nat.card H : ℂ)⁻¹ •
      ∑ h, if φ h * x = x*g then ρ h else 0 := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.smul_apply,LinearMap.sum_apply]
  change (Nat.card H : ℂ)⁻¹ • (∑ h, if φ h * x = x*g then ρ h v else 0) = _
  congr 1
  apply sum_congr rfl
  intro h _
  split <;> rfl

theorem coind_char [FiniteDimensional ℂ V] (g : G) :
    (coind φ ρ).character g =
    ∑ x, mean (fun h ↦ if φ h * x = x*g then ρ.character h else 0) := by
  rw [character,resolve,map_sum]
  apply sum_congr rfl
  intro x _
  rw [trace_comp_comm',diagonal,map_smul,map_sum,mean_eq]
  simp only [smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro h _
  split <;> simp [character]

end BMSZ.Counting.Wreath
