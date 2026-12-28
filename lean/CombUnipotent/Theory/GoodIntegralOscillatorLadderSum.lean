import CombUnipotent.Theory.GoodIntegralOscillatorLadderFactors

/-! # A representative with nonnegative coefficients at every tested element -/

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

variable {N : Submodule ℂ (Model n)} {T S : Implementer n}
    (D : Factors N T) (E : Factors N S) (hi : ∀ u, S.op (T.op u) = u)

include D E hi

theorem off_diagonal {u v : Model n} {r s : ℕ} (hu : Minimal N r u) (hv : Minimal N s v)
    (hne : r ≠ s) : Heisenberg.pairing (T.op u) v = 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [← S.iso,hi,← mirror,E.mixed hv hu h,map_zero]
  exact D.mixed hu hv h

theorem nonnegative (x : ℕ → Model n) (hx : ∀ r, Minimal N r (x r)) (m : ℕ) :
    Positive.Nonnegative (Heisenberg.pairing (T.op (∑ i ∈ range m, x i))
      (∑ i ∈ range m, x i)) := by
  have he : Heisenberg.pairing (T.op (∑ i ∈ range m, x i)) (∑ i ∈ range m, x i) =
      ∑ i ∈ range m, Heisenberg.pairing (T.op (x i)) (x i) := by
    rw [pairing_wave,map_sum,map_sum,map_sum,inner_sum]
    refine sum_congr rfl fun i hi' ↦ ?_
    rw [sum_inner,sum_eq_single_of_mem i hi',pairing_wave]
    intro j _ hj
    rw [← pairing_wave]
    exact off_diagonal D E hi (hx i) (hx j) (Ne.symm hj)
  rw [he,Positive.Nonnegative,Complex.re_sum,Complex.im_sum]
  exact ⟨sum_nonneg fun i _ ↦ (D.diagonal (hx i)).1,
    sum_eq_zero fun i _ ↦ (D.diagonal (hx i)).2⟩

omit D E hi in
theorem witness (N : Submodule ℂ (Model n)) {u : Model n} (hu : u ∈ algebraic n) :
    ∃ v, u-v ∈ N ∧ ∀ (T S : Implementer n), Factors N T → Factors N S →
      (∀ w, S.op (T.op w) = w) → Positive.Nonnegative (Heisenberg.pairing (T.op v) v) := by
  obtain ⟨m,hm⟩ := exists_cutoff hu
  obtain ⟨x,hx,he⟩ := representative_sum N hm
  exact ⟨_,he,fun _ _ D E hi ↦ nonnegative D E hi x hx m⟩

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
