import CombUnipotent.Cartans.RealMatrixSpLayout

/-! # Unit vectors on one side of each pair in the original space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Regular Standard Sum
variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

open Lines
namespace Layout
variable {R : Element C} (X : R.Layout)

abbrev Axis := Axes X.t X.s X.r (Fin X.a)
abbrev Index := LinesOf X.t X.s X.r (Fin X.a)

def data : Data X.Index := (signs (C := C)).model X.t X.s X.r (Fin X.a) X.real

def start (i : X.Axis) : V := R.weights (X.axes (i,false))

def seed : X.Axis → V
  | inl (j,true) => C.d • C.L (X.start (inl (j,false)))
  | i => X.start i

theorem start_unit (i : X.Axis) : C.h (X.start i) (X.start i) = 1 := by
  rw [start,R.weights_h,ite_eq_left rfl]

theorem start_eigen (i : X.Axis) : R.op.HasEigenvector (X.axes (i,false)).val (X.start i) :=
  ⟨mem_eigenspace_iff.mpr (R.weights_eigen _),R.weights.ne_zero _⟩

theorem seed_unit (i : X.Axis) : C.h (X.seed i) (X.seed i) = 1 := by
  rcases i with ⟨j,_|_⟩|i
  · exact X.start_unit _
  · let v := X.start (inl (j,false))
    change C.h (C.d • C.L v) (C.d • C.L v) = 1
    rcases mul_self_eq_one_iff.mp C.d_sq with hd|hd
    · rw [hd,one_smul,h_L,X.start_unit]
    · rw [hd,neg_smul,one_smul,ClassicalSpace.h,map_neg,map_neg,map_neg,LinearMap.neg_apply,
        map_neg,neg_neg]
      exact (h_L _ _).trans (X.start_unit _)
  · exact X.start_unit _

theorem opposite (j : Fin X.t) :
    (X.axes (inl (j,true),false)).val = -conj (X.axes (inl (j,false),false)).val := by
  rw [← R.bar_val,← R.partner_val,← X.bar,← X.pair]
  norm_num [Lines.bar,onLines_apply,realAction,complexPair]

theorem seed_weight (i : X.Axis) :
    R.op (X.seed i) = (X.axes (i,false)).val • X.seed i := by
  rcases i with ⟨j,_|_⟩|i
  · exact R.weights_eigen _
  · rw [seed,map_smul,R.L_weight (X.start_eigen _),X.opposite,smul_comm]
  · exact R.weights_eigen _

theorem seed_eigen (i : X.Axis) : R.op.HasEigenvector (X.axes (i,false)).val (X.seed i) := by
  refine ⟨mem_eigenspace_iff.mpr (X.seed_weight _),?_⟩
  intro h
  have hh := X.seed_unit i
  simp [h,ClassicalSpace.h] at hh

end Layout

end Element

end BMSZ.Counting.RealMatrix.Regular
