import CombUnipotent.Analysis.BalancedVacuumDifferential
import CombUnipotent.Analysis.SymplecticCartan

/-! # Reading the annihilation coordinates from an adapted real frame -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Complex (I)
open Module

variable {l : ℕ}

def unitAxis (j : Fin l × Bool) : Phase l := EuclideanSpace.single j 1

theorem unitAxis_apply (j i : Fin l × Bool) : unitAxis j i = if i = j then 1 else 0 := by
  simp [unitAxis,eq_comm]

theorem turn_axis (j : Fin l) : turn l (unitAxis (j,true)) = unitAxis (j,false) := by
  ext ⟨i,b⟩
  cases b <;> simp [unitAxis_apply]

def cturn (l : ℕ) : Module.End ℂ (CPhase l) where
  toFun x p := if p.2 then -x (p.1,false) else x (p.1,true)
  map_add' x y := by ext ⟨i,b⟩; cases b <;> simp [add_comm]
  map_smul' r x := by ext ⟨i,b⟩; cases b <;> simp

theorem cturn_inc (x : Phase l) : cturn l (inc x) = inc (turn l x) := by
  funext ⟨i,b⟩
  cases b <;> simp [cturn]

/-- The quarter turn has eigenvalue i on these vectors. -/
def minusLine (v : Fin l → ℂ) : CPhase l :=
  fun p ↦ if p.2 then v p.1 else -I * v p.1

theorem cturn_eigen (z : CPhase l) :
    cturn l z = I • z ↔ z = minusLine (fun i ↦ z (i,true)) := by
  constructor
  · intro he
    funext ⟨i,b⟩
    cases b
    · change z (i,false) = -I * z (i,true)
      have h : -z (i,false) = I * z (i,true) := congrFun he (i,true)
      rw [neg_mul,← h,neg_neg]
    · rfl
  · intro he
    funext ⟨i,b⟩
    have h : z (i,false) = -I * z (i,true) := congrFun he (i,false)
    cases b <;> simp [cturn,h,← mul_assoc]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}

namespace Adapted

theorem cturn_frame (F : Adapted C l) (z : CPhase l) :
    F.e (cturn l z) = -C.L (F.e z) := by
  rw [← split z,map_add,map_smul,cturn_inc,cturn_inc,map_add,map_smul,F.quarter,F.quarter,
    map_add,map_smul,map_add,map_smul,smul_neg,neg_add]

variable [FiniteDimensional ℂ V] {hd : C.IsHoweDual D}
  (F : Adapted (C.howeSpace D hd) l)

theorem mem_iff (z : CPhase l) :
    F.e z ∈ C.polarization D ↔ z = minusLine (fun i ↦ z (i,true)) := by
  rw [← cturn_eigen,← F.e.injective.eq_iff,F.cturn_frame,map_smul,C.mem_polarization_iff_eigen,
    neg_smul,neg_eq_iff_eq_neg]
  rfl

def polarEquiv : C.polarization D ≃ₗ[ℂ] (Fin l → ℂ) where
  toFun u i := F.e.symm u.val (i,true)
  invFun v := ⟨F.e (minusLine v), (F.mem_iff _).mpr rfl⟩
  left_inv u := by
    apply Subtype.ext
    have h := (F.mem_iff (F.e.symm u.val)).mp (by rw [F.e.apply_symm_apply]; exact u.property)
    change F.e (minusLine (fun i ↦ F.e.symm u.val (i,true))) = u.val
    rw [← h,F.e.apply_symm_apply]
  right_inv v := by
    funext i
    change F.e.symm (F.e (minusLine v)) (i,true) = _
    rw [F.e.symm_apply_apply]
    rfl
  map_add' u v := by ext i; simp
  map_smul' a u := by ext i; simp

def annihilationBasis : Basis (Fin l) ℂ (C.polarization D) :=
  (Pi.basisFun ℂ (Fin l)).map F.polarEquiv.symm

theorem annihilation_vector (j : Fin l) :
    (F.annihilationBasis j).val =
      F.vec (unitAxis (j,true)) - I • F.vec (unitAxis (j,false)) := by
  change F.e (minusLine (Pi.basisFun ℂ (Fin l) j)) =
    F.e (inc (unitAxis (j,true))) - I • F.e (inc (unitAxis (j,false)))
  rw [← map_smul,← map_sub]
  apply congrArg F.e
  funext ⟨i,b⟩
  cases b <;> by_cases h : i = j <;> simp [minusLine,unitAxis_apply,h]

theorem annihilation_repr (x : C.polarization D) (i : Fin l) :
    F.annihilationBasis.repr x i = F.e.symm x.val (i,true) := by
  rw [annihilationBasis,Basis.map_repr,LinearEquiv.symm_symm,LinearEquiv.trans_apply,Pi.basisFun_repr]
  rfl

end Adapted
end BMSZ.Analysis.Symplectic
