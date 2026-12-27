import CombUnipotent.Theory.MixedParameterQuaternionLine

/-! # The centralizer of quaternionic conjugate symmetry on one line -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Scalar

def quaternionAction : Quaternion ℝ →+* Module.End ℂ (ℂ × ℂ) where
  toFun := left
  map_one' := by
    have ha : first 1 = 1 := by apply Complex.ext <;> simp [first]
    have hb : second 1 = 0 := by apply Complex.ext <;> simp [second]
    apply LinearMap.ext
    intro x
    simp [left_apply,ha,hb]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> simp [mul_apply_eq_comp,left_apply,first_mul,second_mul] <;> ring
  map_zero' := by
    have ha : first 0 = 0 := rfl
    have hb : second 0 = 0 := rfl
    apply LinearMap.ext
    intro x
    simp [left_apply,ha,hb]
  map_add' a b := by
    have ha : first (a+b) = first a + first b := rfl
    have hb : second (a+b) = second a + second b := rfl
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> simp [left_apply,ha,hb] <;> ring

theorem two_columns {f g : Module.End ℂ (ℂ × ℂ)}
    (a : Intertwines quaternionJ quaternionJ f) (b : Intertwines quaternionJ quaternionJ g)
    (h : f (1,0) = g (1,0)) : f = g := by
  have he : quaternionJ (1,0) = (0,1) := by
    change (-conj (0 : ℂ),conj (1 : ℂ)) = _
    simp
  have h' : f (0,1) = g (0,1) := by rw [← he,← a,← b,h]
  apply LinearMap.ext
  intro x
  have e : x = x.1 • ((1,0) : ℂ × ℂ) + x.2 • ((0,1) : ℂ × ℂ) := by
    apply Prod.ext <;> simp
  rw [e,map_add,map_add,map_smul,map_smul,h,h',map_smul,map_smul]

def quaternion : Scalar (Quaternion ℝ) quaternionJ where
  act := quaternionAction
  commutes := left_commutes
  faithful := quaternionAction.injective
  exhaustive f h := by
    let z := f (1,0)
    let a : Quaternion ℝ := ⟨z.1.re,z.1.im,z.2.re,-z.2.im⟩
    have ha : first a = z.1 := rfl
    have hb : second a = conj z.2 := rfl
    refine ⟨a,two_columns (left_commutes a) h ?_⟩
    change left a (1,0) = _
    rw [left_apply,ha,hb]
    simp [z]

end Scalar

end BMSZ.Theory.MixedParameter
