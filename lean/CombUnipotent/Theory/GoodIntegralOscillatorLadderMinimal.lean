import CombUnipotent.Theory.GoodIntegralOscillatorLadderOrthogonal

/-! # A finite representative with minimal pieces in every degree -/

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

variable {N : Submodule ℂ (Model n)} {r : ℕ} {u : Model n}

theorem minimal_zero : Minimal N r 0 := by
  refine ⟨Submodule.zero_mem _,fun v _ ↦ ?_⟩
  rw [pairing_wave,map_zero,inner_zero_left]

theorem representative_sum (N : Submodule ℂ (Model n)) (hu : u ∈ cutoff n r) :
    ∃ x : ℕ → Model n, (∀ m, Minimal N m (x m)) ∧ u - ∑ i ∈ range r, x i ∈ N := by
  induction r generalizing u with
  | zero =>
    refine ⟨fun _ ↦ 0,fun _ ↦ minimal_zero,?_⟩
    simp only [cutoff,Submodule.mem_bot] at hu
    simp [hu]
  | succ r ih =>
    obtain ⟨v,w,hv,hw,he⟩ := representative N hu
    obtain ⟨x,hx,hq⟩ := ih hw
    let y (m : ℕ) := if m = r then v else x m
    have hy (m) : Minimal N m (y m) := by
      by_cases hm : m = r
      · subst m
        simpa [y] using hv
      simpa [y,hm] using hx m
    refine ⟨y,hy,?_⟩
    have he' : (∑ i ∈ range r, y i) = ∑ i ∈ range r, x i :=
      sum_congr rfl fun i hi ↦ ite_eq_right (mem_range.mp hi).ne
    rw [sum_range_succ,he',show y r = v by simp [y],
      show u - ((∑ i ∈ range r, x i) + v) = u-(v+w)+(w-∑ i ∈ range r, x i) by abel]
    exact Submodule.add_mem _ he hq

theorem Minimal.fixed (hu : Minimal N r u) {v : Model n} (hv : v ∈ grade n r)
    (he : v-u ∈ N) (hi : Heisenberg.pairing v v = Heisenberg.pairing u u) : v = u := by
  have ho := hu.orthogonal (v-u)
    ⟨Submodule.sub_mem _ hv hu.homogeneous,Submodule.mem_sup_left he⟩
  have ho' := congrArg conj ho
  rw [mirror,map_zero] at ho'
  apply sub_eq_zero.mp
  apply separates
  simp only [pairing_wave,map_sub,inner_sub_left,inner_sub_right] at *
  rw [hi]
  linear_combination -ho - ho'

theorem Minimal.harmonic (hu : Minimal N r u) (B : Frame n) (t : Fin n → ℝ)
    (hp : ∀ m, ∀ w ∈ grade n m, quadratic B t up w ∈ smaller N (m+1+1)) :
    Harmonic B t u := by
  refine harmonic_test B t hu.homogeneous ?_
  rintro m rfl w hw
  exact hu.orthogonal _ ⟨quadratic_up B t hw,hp _ w hw⟩

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
