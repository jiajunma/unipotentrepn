import CombUnipotent.Cartans.RealMatrixMarkedReturn

/-! # Inducing comparison between any two orbit representatives -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanD CartanD.Langlands
open CartanB.Langlands (Axis N)
open Cartans Orbit Symbols Continuation
variable {t s r n : ℕ} {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

variable (x y : Parameter e o) (u : Wreath.joint B G) (hu : u.val • point x = point y)

include hu

theorem lift_conjugate (k : Physical x) (l : Physical y) (hl : l.val = u * k.val * u⁻¹) :
    imaginary y l = imaginary x k := by
  obtain ⟨g,hg,_⟩ := (same y (u.val • x)).mp hu.symm
  rw [cross_chart,← mul_assoc] at hg
  have h : incl g * x.chart = y.chart * block e u.val :=
    mul_inv_eq_iff_eq_mul.mp hg.symm
  let a := (physicalLift x k).val
  let b := (physicalLift y l).val
  have ha : incl a * x.chart = x.chart * block e k.val.val := square x (enlarge x k)
  have hb : incl b * y.chart = y.chart * block e l.val.val := square y (enlarge y l)
  have hh : l.val.val * u.val = u.val * k.val.val := by
    rw [hl,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,inv_mul_cancel_right]
  have he : b * g = g * a := by
    apply incl_injective
    apply mul_right_cancel (b := x.chart)
    rw [map_mul,map_mul,mul_assoc,mul_assoc,h,ha,← mul_assoc,← mul_assoc,h,hb,
      mul_assoc,← map_mul,hh,map_mul,mul_assoc]
  have hs := congrArg (sign (Fin t) A s r false) he
  rw [map_mul,map_mul,mul_comm _ (sign _ _ _ _ _ g)] at hs
  exact mul_left_cancel₀ (IsUnit.ne_zero ((Group.isUnit g).map _)) hs

theorem in_stabilizer (k : Wreath.joint B G) :
    k ∈ Physical x ↔ u * k * u⁻¹ ∈ Physical y := by
  change k.val • point x = point x ↔ (u.val * k.val * u.val⁻¹) • point y = point y
  rw [← hu,mul_smul,inv_smul_smul,mul_smul,(MulAction.injective u.val).eq_iff]

def rowChange (hu : u.val • point x = point y) :
    InducingChange (MulEquiv.refl (Wreath.joint B G))
      (onSubgroup (Physical x) (imaginary x)) (onSubgroup (Physical y) (imaginary y)) where
  base := u⁻¹
  small := Equiv.subtypeEquiv (MulAut.conj u).toEquiv (in_stabilizer x y u hu)
  square k := by
    change u⁻¹ * (u * k.val * u⁻¹) = k.val * u⁻¹
    rw [mul_assoc,inv_mul_cancel_left]
  sign k := lift_conjugate x y u hu k _ rfl

end BMSZ.Counting.RealMatrix.TypeDModel
