import CombUnipotent.Theory.MixedParameterRealLine

/-! # The quaternionic line in complex coordinates -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Scalar

def quaternionJ : (ℂ × ℂ) →ₗ⋆[ℂ] ℂ × ℂ where
  toFun x := (-conj x.2,conj x.1)
  map_add' x y := by simp [add_comm]
  map_smul' a x := by simp

theorem quaternion_square : JSquare true quaternionJ := by
  intro x
  change (-conj (conj x.1),conj (-conj x.2)) = (-1 : ℂ) • x
  simp
  rfl

def first (a : Quaternion ℝ) : ℂ := ⟨a.re,a.imI⟩
def second (a : Quaternion ℝ) : ℂ := ⟨a.imJ,a.imK⟩

theorem first_mul (a b : Quaternion ℝ) :
    first (a*b) = first a * first b - second a * conj (second b) := by
  apply Complex.ext <;> simp [first,second] <;> ring

theorem second_mul (a b : Quaternion ℝ) :
    second (a*b) = first a * second b + second a * conj (first b) := by
  apply Complex.ext <;> simp [first,second] <;> ring

def left (a : Quaternion ℝ) : Module.End ℂ (ℂ × ℂ) where
  toFun x := (first a * x.1 - second a * x.2,conj (second a) * x.1 + conj (first a) * x.2)
  map_add' x y := by apply Prod.ext <;> simp <;> ring
  map_smul' c x := by apply Prod.ext <;> simp <;> ring

theorem left_apply (a : Quaternion ℝ) (x : ℂ × ℂ) :
    left a x = (first a * x.1 - second a * x.2,
      conj (second a) * x.1 + conj (first a) * x.2) := rfl

theorem left_commutes (a : Quaternion ℝ) : Intertwines quaternionJ quaternionJ (left a) := by
  intro x
  change (-conj (left a x).2,conj (left a x).1) = left a (-conj x.2,conj x.1)
  apply Prod.ext <;> simp [left_apply] <;> ring

end Scalar

end BMSZ.Theory.MixedParameter
