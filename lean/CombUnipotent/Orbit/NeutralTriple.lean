import CombUnipotent.Orbit.NeutralForm
import CombUnipotent.Orbit.StringFamily
import Mathlib.Algebra.Lie.Sl2

/-! # The sl₂ triple of a family, including the degenerate zero orbit -/

noncomputable section

namespace BMSZ.Orbit
open LinearMap Module ClassicalSpace StringSpace BMSZ.Orbit.OrthogonalFamily
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {l : ℕ}

theorem triple_or_zero {H E F : Module.End ℂ V}
    (h₁ : ∀ x, E (F x) - F (E x) = H x)
    (h₂ : ∀ x, H (E x) - E (H x) = (2:ℂ) • E x)
    (h₃ : ∀ x, H (F x) - F (H x) = -(2:ℂ) • F x) :
    IsSl2Triple H E F ∨ (H = 0 ∧ E = 0 ∧ F = 0) := by
  by_cases hz : H = 0
  · right
    subst H
    refine ⟨rfl,LinearMap.ext fun x ↦ ?_,LinearMap.ext fun x ↦ ?_⟩
    · have he := h₂ x
      simp only [LinearMap.zero_apply,map_zero,sub_zero] at he
      exact (smul_eq_zero.mp he.symm).resolve_left (by norm_num)
    · have hf := h₃ x
      simp only [LinearMap.zero_apply,map_zero,sub_zero] at hf
      exact (smul_eq_zero.mp hf.symm).resolve_left (by norm_num)
  left
  refine ⟨hz,?_,?_,?_⟩
  · rw [Ring.lie_def]; exact LinearMap.ext h₁
  · rw [Ring.lie_def,two_smul]
    exact LinearMap.ext fun x ↦ (h₂ x).trans (two_smul ℂ _)
  · rw [Ring.lie_def,two_smul]
    exact LinearMap.ext fun x ↦ (h₃ x).trans (by rw [neg_smul,two_smul]; rfl)

theorem StringSpace.triple (n : ℕ) :
    IsSl2Triple (neutral (V := V) n) (shift n) (lowering n) ∨
      (neutral (V := V) n = 0 ∧ shift (V := V) n = 0 ∧ lowering (V := V) n = 0) :=
  triple_or_zero ef he hf

namespace StringFamily

variable (A : StringFamily C l)

def H : Module.End ℂ A.module := sumMap fun i ↦ neutral i.val
def F : Module.End ℂ A.module := sumMap fun i ↦ lowering i.val

theorem real_H : RealElement A.family.space A.H :=
  A.family.element fun i ↦ neutral_real (A.M i).space i.val

theorem real_F : RealElement A.family.space A.F :=
  A.family.element fun i ↦ lowering_real (A.M i).space i.val

theorem triple : IsSl2Triple A.H A.X A.F ∨ (A.H = 0 ∧ A.X = 0 ∧ A.F = 0) :=
  triple_or_zero (fun x ↦ funext fun i ↦ ef (x i))
    (fun x ↦ funext fun i ↦ he (x i)) (fun x ↦ funext fun i ↦ hf (x i))

theorem lie (h : A.X ≠ 0) : IsSl2Triple A.H A.X A.F :=
  A.triple.resolve_right fun hz ↦ h hz.2.1

theorem weights (x : A.module) (i : Fin l) (j : Fin (i.val+1)) :
    A.H x i j = (twice j : ℂ) • x i j := rfl

end StringFamily
end BMSZ.Orbit
