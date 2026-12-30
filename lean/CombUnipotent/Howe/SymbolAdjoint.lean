import CombUnipotent.Annihilator.LeadingWord
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Infinitesimal invariance of tests in one PBW degree

Only the scalar function obtained after applying a linear test is
differentiated. The enveloping algebra needs no topology.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module LieAlgebra
open scoped Classical

namespace LieData
variable {D : LieData}

def ShortTest (t : Dual ℂ D.U) (d : ℕ) : Prop :=
  ∀ l : List D.L, l.length < d → t (word D.gen l) = 0

def bracketTest (t : Dual ℂ D.U) (y : D.L) : Dual ℂ D.U :=
  t.comp (LinearMap.mulLeft ℂ (D.gen y) - LinearMap.mulRight ℂ (D.gen y))

theorem bracketTest_apply (t : Dual ℂ D.U) (y : D.L) (u : D.U) :
    D.bracketTest t y u = t (D.gen y * u - u * D.gen y) := rfl

theorem ShortTest.bracket {t : Dual ℂ D.U} {d : ℕ} (h : D.ShortTest t d) (y : D.L) :
    D.ShortTest (D.bracketTest t y) d := by
  intro l
  induction l generalizing t d with
  | nil =>
    intro _
    rw [bracketTest_apply,show word D.gen [] = 1 from rfl,mul_one,one_mul,sub_self,map_zero]
  | cons x l ih =>
    intro hl
    rw [List.length_cons] at hl
    have ht : D.ShortTest (D.prefixDual t (D.gen x)) (l.length+1) :=
      fun p hp ↦ h (x::p) (by rw [List.length_cons]; omega)
    rw [bracketTest_apply,word_cons,
      show D.gen y * (D.gen x * word D.gen l) - D.gen x * word D.gen l * D.gen y =
        D.gen (ad ℂ D.L y x) * word D.gen l +
          D.gen x * (D.gen y * word D.gen l - word D.gen l * D.gen y) by
        rw [D.bracket_gen,sub_mul,mul_sub]
        simp only [mul_assoc]
        abel,map_add,← word_cons,h (ad ℂ D.L y x::l) hl,zero_add]
    exact ih ht (by omega)

theorem bracket_power (t : Dual ℂ D.U) (x y : D.L) (d : ℕ) :
    HasDerivAt (fun a : ℂ ↦ t (D.gen (x + a • ⁅y,x⁆) ^ d))
      (D.bracketTest t y (D.gen x ^ d)) 0 := by
  induction d generalizing t with
  | zero =>
    simp only [pow_zero,bracketTest_apply,mul_one,one_mul,sub_self,map_zero]
    exact hasDerivAt_const _ _
  | succ d ih =>
    let v := fun a : ℂ ↦ D.gen (x + a • ⁅y,x⁆) ^ d
    let g := fun z : D.L ↦ D.prefixDual t (D.gen z)
    have h (z : D.L) : HasDerivAt (fun a : ℂ ↦ g z (v a))
        (D.bracketTest (g z) y (D.gen x ^ d)) 0 := ih (g z)
    have e (a : ℂ) : t (D.gen (x + a • ⁅y,x⁆) ^ (d+1)) =
        g x (v a) + a * g ⁅y,x⁆ (v a) := by
      rw [pow_succ',map_add D.gen,map_smul D.gen,add_mul,smul_mul_assoc,map_add,map_smul,
        ← map_smul D.gen,← map_add D.gen]
      rfl
    simp_rw [e]
    convert (h x).add ((hasDerivAt_id' (0 : ℂ)).mul (h ⁅y,x⁆)) using 1
    rw [zero_mul,add_zero,one_mul,bracketTest_apply,bracketTest_apply]
    simp only [g,v,prefixDual,LinearMap.comp_apply,zero_smul,
      add_zero,← ad_apply ℂ,D.bracket_gen,pow_succ',← map_add]
    congr 1
    change _ = D.gen x * (_ - _) + (D.gen y * D.gen x - D.gen x * D.gen y) * D.gen x ^ d
    rw [mul_sub,sub_mul]
    simp only [mul_assoc]
    abel

end LieData
end BMSZ.Counting.Continuation.AV
