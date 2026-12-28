import CombUnipotent.Theory.GoodIntegralOscillatorLadderGrade

/-! # The number operator and its homogeneous eigenspaces -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

theorem down_mem {r : ℕ} {u : Model n} (hu : u ∈ grade n (r+1)) (v : Coord n) :
    down v u ∈ grade n r := by
  induction r generalizing u with
  | zero =>
    have hs : grade n 1 ≤ (grade n 0).comap (down v).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change down v (up (axis (j 0)) (Vacuum.vector n)) ∈ grade n 0
      rw [commute,down_vacuum,map_zero,zero_add]
      exact Submodule.smul_mem _ _ vacuum_mem
    exact hs hu
  | succ r ih =>
    have hs : grade n (r+1+1) ≤ (grade n (r+1)).comap (down v).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change down v (up (axis (j 0)) (word n (r+1) (Fin.tail j))) ∈ grade n (r+1)
      rw [commute]
      have hm := word_mem (Fin.tail j)
      exact Submodule.add_mem _ (axis_up (ih hm) _) (Submodule.smul_mem _ _ hm)
    exact hs hu

def number (B : Frame n) : Model n →ₗ[ℂ] Model n :=
  ∑ i, (up (B.v i)).toLinearMap.comp (down (B.v i)).toLinearMap

theorem number_apply (B : Frame n) (u : Model n) :
    number B u = ∑ i, up (B.v i) (down (B.v i) u) := by
  simp only [number,LinearMap.sum_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]

theorem step (B : Frame n) (u : Model n) (v : Coord n) :
    number B (up v u) = up v (number B u) + (4:ℂ) • up v u := by
  simp only [number_apply,commute,map_add,map_smul,up_comm (B.v _) v,
    sum_add_distrib,map_sum,mul_smul]
  rw [← Finset.smul_sum,sum_up]

theorem word_number (B : Frame n) {r : ℕ} (j : Fin r → Fin n) :
    number B (word n r j) = (4*(r:ℂ)) • word n r j := by
  induction r with
  | zero => simp [word,number_apply,down_vacuum]
  | succ r ih =>
    rw [word,step,ih,map_smul,← add_smul,Nat.cast_succ,mul_add,mul_one]

theorem euler (B : Frame n) {r : ℕ} {u : Model n} (hu : u ∈ grade n r) :
    ∑ i, up (B.v i) (down (B.v i) u) = (4*(r:ℂ)) • u := by
  rw [← number_apply]
  have hs : grade n r ≤ LinearMap.ker
      (number B - (4*(r:ℂ)) • LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (word_number B j))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hs hu))

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
