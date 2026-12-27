import CombUnipotent.Analysis.SchwartzScalar
import CombUnipotent.Analysis.SymplecticUniversalCover
import CombUnipotent.Analysis.SymplecticSumForms

/-! # Projection of real phase coordinates to each Howe summand -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Heisenberg ClassicalSpace
open scoped InnerProductSpace

variable {X Y Z W : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace X} {Q : ClassicalSpace Y} {R : ClassicalSpace Z} {D : ClassicalSpace W}

namespace OrthogonalSum
open CompactFrame

variable {l m n : ℕ} (A : Kernel.Orth l m n)

def part (D : Coord n →L[ℝ] Coord l) : Phase n →ₗ[ℝ] Phase l :=
  ((read l).symm.toLinearEquiv.toLinearMap.comp (D.prodMap D).toLinearMap).comp
    (read n).toLinearEquiv.toLinearMap

def leftPart : Phase n →ₗ[ℝ] Phase l :=
  part ((ContinuousLinearMap.fst ℝ _ _).comp (Kernel.coordinates A).toContinuousLinearMap)

def rightPart : Phase n →ₗ[ℝ] Phase m :=
  part ((ContinuousLinearMap.snd ℝ _ _).comp (Kernel.coordinates A).toContinuousLinearMap)

theorem first_point (x : Phase n) (z : ℝ) :
    Kernel.first A (point x z) = point (leftPart A x) z := rfl

theorem last_point (x : Phase n) (z : ℝ) :
    Kernel.last A (point x z) = point (rightPart A x) 0 := rfl

theorem part_turn (D : Coord n →L[ℝ] Coord l) (x : Phase n) :
    part D (turn n x) = turn l (part D x) := by
  ext ⟨i,b⟩
  cases b
  · rfl
  · change D (-(read n x).2) i = -D (read n x).2 i
    rw [map_neg]
    rfl

theorem left_turn (x : Phase n) : leftPart A (turn n x) = turn l (leftPart A x) :=
  part_turn _ x

theorem right_turn (x : Phase n) : rightPart A (turn n x) = turn m (rightPart A x) :=
  part_turn _ x

theorem part_metric (x y : Phase n) :
    ⟪leftPart A x,leftPart A y⟫_ℝ + ⟪rightPart A x,rightPart A y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [← read_metric,← read_metric,← read_metric]
  unfold Canonical.euclidean
  rw [Kernel.dot_split A (read n x).1, Kernel.dot_split A (read n x).2,add_add_add_comm]
  rfl

theorem parts_injective {x y : Phase n} (hl : leftPart A x = leftPart A y)
    (hr : rightPart A x = rightPart A y) : x = y := by
  have hs := part_metric A (x-y) (x-y)
  rw [map_sub,map_sub,hl,hr,sub_self,sub_self,inner_zero_left,inner_zero_left,
    add_zero,eq_comm,inner_self_eq_zero,sub_eq_zero] at hs
  exact hs

variable (d : OrthogonalSum D Q R) [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
  [FiniteDimensional ℂ Z] [FiniteDimensional ℂ W]
  (a : P.IsHoweDual Q) (b : R.IsHoweDual P) (c : D.IsHoweDual P)

variable (F : Adapted (P.howeSpace Q a) l) (J : Adapted (R.howeSpace P b) m)
  (K : Adapted (D.howeSpace P c) n)

include d F J K in
theorem dimension : n = l + m := by
  have h₁ := F.e.finrank_eq
  have h₂ := J.e.finrank_eq
  have h₃ := K.e.finrank_eq
  have h₄ := d.e.finrank_eq
  simp only [CPhase,finrank_pi,finrank_linearMap,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,finrank_prod] at h₁ h₂ h₃ h₄
  rw [h₄,add_mul,mul_comm (finrank ℂ Y)] at h₃
  omega

end OrthogonalSum
end BMSZ.Analysis.Symplectic
