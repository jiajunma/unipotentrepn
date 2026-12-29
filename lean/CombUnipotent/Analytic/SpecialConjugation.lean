import CombUnipotent.Analytic.SpecialAction
import CombUnipotent.Analytic.LieImages

/-! # Conjugation on the traceless Lie algebra -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

theorem special_act_incl {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.GeneralLinearGroup ι
    ℂ) (x : SpecialLie ι) :
    specialIncl (specialAct g x) = unitAdj (Matrix ι ι ℂ) g (specialIncl x) := by rfl

theorem special_act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (g h : Matrix.GeneralLinearGroup ι
    ℂ) (x : SpecialLie ι) :
    specialAct (g * h) x = specialAct g (specialAct h x) := by
  apply Subtype.ext
  change unitAdj (Matrix ι ι ℂ) (g * h) (specialIncl x) =
    unitAdj (Matrix ι ι ℂ) g (unitAdj (Matrix ι ι ℂ) h (specialIncl x))
  rw [map_mul]
  rfl

theorem special_act_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.GeneralLinearGroup
    ι ℂ) (x y : SpecialLie ι) :
    specialAct g ⁅x, y⁆ = ⁅specialAct g x, specialAct g y⁆ := by
  apply Subtype.ext
  exact adjoint_unit_bracket g (specialIncl x) (specialIncl y)

theorem special_act_fixed {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.GeneralLinearGroup ι
    ℂ) (x : SpecialLie ι) :
    specialAct g x = x ↔ Commute g.val (specialIncl x) := by
  constructor
  · intro h
    apply (fixed_unit_iff g (specialIncl x)).mp
    exact congrArg (fun y : SpecialLie ι ↦ y.val) h
  · intro h
    apply Subtype.ext
    exact (fixed_unit_iff g (specialIncl x)).mpr h

theorem special_act_power {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.GeneralLinearGroup ι
    ℂ) (x : SpecialLie ι) (k : ℕ) :
    unitAdj (Matrix ι ι ℂ) g ((specialIncl x) ^ k) = (specialIncl (specialAct g x)) ^ k := by
  exact unit_conjugate_power g (specialIncl x) k

theorem special_act_transport {ι : Type*} [Fintype ι] [DecidableEq ι] (g :
    Matrix.GeneralLinearGroup ι ℂ) (x y : SpecialLie ι) :
    specialAct g x = y ↔ g.val * specialIncl x = specialIncl y * g.val := by
  constructor
  · intro h
    have h' := congrArg (fun z : SpecialLie ι => specialIncl z) h
    change g.val * specialIncl x * (g⁻¹).val = specialIncl y at h'
    have h'' := congrArg (fun z : Matrix ι ι ℂ => z * g.val) h'
    simpa only [mul_assoc, Units.inv_mul, mul_one] using h''
  · intro h
    apply Subtype.ext
    change g.val * specialIncl x * (g⁻¹).val = specialIncl y
    have h' := congrArg (fun z : Matrix ι ι ℂ => z * (g⁻¹).val) h
    simpa only [mul_assoc, Units.mul_inv, mul_one] using h'

theorem special_act_triple {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.GeneralLinearGroup ι
    ℂ) {h e f : SpecialLie ι} (t : Triple h e f) :
    Triple (specialAct g h) (specialAct g e) (specialAct g f) := by
  let A : SpecialLie ι →ₗ⁅ℂ⁆ SpecialLie ι :=
    { toLinearMap := specialAct g
      map_lie' := by
        intro x y
        exact Subtype.ext (adjoint_unit_bracket g (specialIncl x) (specialIncl y)) }
  exact map_triple A t

theorem special_act_pairing {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.GeneralLinearGroup
    ι ℂ) (x y : SpecialLie ι) :
    Matrix.trace (specialIncl (specialAct g x) * specialIncl (specialAct g y)) = Matrix.trace
      (specialIncl x * specialIncl y) := by
  change Matrix.trace (unitAdj (Matrix ι ι ℂ) g (specialIncl x) * unitAdj (Matrix ι ι ℂ) g (specialIncl y)) = Matrix.trace (specialIncl x * specialIncl y)
  rw [← unit_conjugate_product g]
  exact matrix_trace_conjugation g (specialIncl x * specialIncl y)

theorem special_act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : SpecialLie ι) :
    specialAct 1 x = x := by
  apply Subtype.ext
  change unitAdj (Matrix ι ι ℂ) 1 (specialIncl x) = specialIncl x
  rw [map_one] <;> rfl

end BMSZ.Counting.Analytic
