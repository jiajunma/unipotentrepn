import CombUnipotent.Fock.CovariantAmbient

/-! # Rank-one shears inside the ambient symplectic Lie algebra -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

variable {I J : Type}

def nil (e : Bool) : Module.End ℂ Plane where
  toFun z := if e then (z.2,0) else (0,-z.1)
  map_add' v w := by cases e <;> simp [Prod.mk_add_mk,add_comm]
  map_smul' c v := by cases e <;> simp

variable [DecidableEq I] [DecidableEq J]

def shear (i : Site I J) (e : Bool) : Module.End ℂ (Space I J) where
  toFun v := Pi.single i (nil e (v i))
  map_add' v w := by
    funext j
    by_cases h : j = i <;> simp [h]
  map_smul' c v := by
    funext j
    by_cases h : j = i <;> simp [h]

theorem shear_apply (i : Site I J) (e : Bool) (v : Space I J) :
    shear i e v = Pi.single i (nil e (v i)) := rfl

theorem shear_single (i j : Site I J) (e : Bool) (z : Plane) :
    shear i e (Pi.single j z) =
      if j = i then Pi.single i (nil e z) else 0 := by
  by_cases h : j = i
  · simp [h,shear_apply]
  · simp [h,Ne.symm h,shear_apply]

def rotation (i : Site I J) : Module.End ℂ (Space I J) :=
  shear i false * shear i true - shear i true * shear i false

theorem rotation_apply (i : Site I J) (v : Space I J) :
    rotation i v = Pi.single i ((v i).1,-(v i).2) := by
  funext j
  by_cases h : j = i <;> simp [rotation,mul_apply_eq_comp,shear_apply,h,nil]

variable [Fintype I] [Fintype J]

theorem shear_sp (i : Site I J) (e : Bool) : shear i e ∈ sp I J := by
  rw [sp_iff]
  intro v w
  rw [omega_skew,omega_skew (shear i e w),shear_apply,shear_apply,omega_single,omega_single]
  cases e <;> simp [det,nil,mul_comm]

theorem rotation_sp (i : Site I J) : rotation i ∈ sp I J :=
  sp_bracket (shear_sp i false) (shear_sp i true)

/-- Decomposition in the symplectic Lie algebra, before applying any
representation or selecting a scalar correction on the polynomial model. -/
theorem diagonal_eq (e : Bool) :
    standard (I := I) (J := J) (diagonal e) =
      (∑ i : I, rotation (.inl i,e)) - ∑ j : J, rotation (.inr j,e) := by
  apply LinearMap.ext
  intro v
  funext ⟨s,t⟩
  rw [standard_apply]
  cases s <;> cases e <;> cases t <;>
    simp [LinearMap.sum_apply,Finset.sum_apply,rotation_apply,Pi.single_apply,block,
      LinearEquiv.conj_apply_apply,polar,diagonal,action,dual,act]

end BMSZ.UnitaryFock.Covariant
