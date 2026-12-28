import CombUnipotent.Theory.GoodIntegralOscillatorLadderAdjoint

/-! # Finite homogeneous spaces of real creation words -/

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

/-- Use the coordinate axes to make the generating set finite. -/
def word (n : ℕ) : (r : ℕ) → (Fin r → Fin n) → Model n
  | 0,_ => Vacuum.vector n
  | r+1,j => up (axis (j 0)) (word n r (Fin.tail j))

def grade (n r : ℕ) := Submodule.span ℂ (Set.range (word n r))

instance grade_finite (n r : ℕ) : FiniteDimensional ℂ (grade n r) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem word_mem {r : ℕ} (j : Fin r → Fin n) : word n r j ∈ grade n r :=
  Submodule.subset_span (Set.mem_range_self j)

theorem vacuum_mem : Vacuum.vector n ∈ grade n 0 :=
  word_mem (r := 0) Fin.elim0

theorem grade_zero {u : Model n} (hu : u ∈ grade n 0) :
    ∃ c : ℂ, c • Vacuum.vector n = u := by
  apply Submodule.mem_span_singleton.mp
  have hs : grade n 0 ≤ ℂ ∙ Vacuum.vector n := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_span_singleton_self _
  exact hs hu

theorem down_zero {u : Model n} (hu : u ∈ grade n 0) (v : Coord n) : down v u = 0 := by
  obtain ⟨c,rfl⟩ := grade_zero hu
  rw [map_smul,down_vacuum,smul_zero]

theorem axis_up {r : ℕ} {u : Model n} (hu : u ∈ grade n r) (i : Fin n) :
    up (axis i) u ∈ grade n (r+1) := by
  have hs : grade n r ≤ (grade n (r+1)).comap (up (axis i)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    change up (axis i) (word n r j) ∈ grade n (r+1)
    simpa only [word,Fin.cons_zero,Fin.tail_cons] using word_mem (Fin.cons i j)
  exact hs hu

/-- An orthonormal frame is used through completeness and unit norms. -/
structure Frame (n : ℕ) where
  v : Fin n → Coord n
  expansion : ∀ w, ∑ i, dot (v i) w • v i = w
  unit : ∀ i, dot (v i) (v i) = 1

def standard (n : ℕ) : Frame n where
  v := axis
  expansion w := by
    simp only [axis_dot]
    convert Finset.univ_sum_single w using 1
    exact Finset.sum_congr rfl fun i _ ↦ by ext j; simp [axis,Pi.single_apply]
  unit i := by rw [axis_dot]; simp [axis]

theorem sum_up (B : Frame n) (u : Model n) (v : Coord n) :
    ∑ i, (dot (B.v i) v : ℂ) • up (B.v i) u = up v u := by
  have he := congrArg (raise u) (B.expansion v)
  simpa only [map_sum,map_smul,Complex.coe_smul,raise_apply] using he

theorem up_mem {r : ℕ} {u : Model n} (hu : u ∈ grade n r) (v : Coord n) :
    up v u ∈ grade n (r+1) := by
  rw [← sum_up (standard n)]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (axis_up hu i)

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
