import CombUnipotent.Theory.MixedBoundNormalOrder

/-! # Elimination of the leading monomial in each coordinate relation -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ} (a : Fin r → Coordinate B.V)


def eliminable (m : Fin r →₀ ℕ) : Prop :=
  ∃ p ∈ equations B I a, m ∈ p.support ∧ ∀ y ∈ p.support, priority y ≤ priority m

theorem shifted_term (x y : Fin r →₀ ℕ) (c : ℂ) :
    on_coordinates B I a (monomial x 1 * monomial y c) =
      c • on_coordinates B I a (monomial (x+y) 1) := by
  rw [monomial_mul_monomial,one_mul,← map_smul,← map_smul,smul_eq_mul,mul_one]

theorem eliminate_add (U : Submodule ℂ (GradedQuotient B I))
    (m x : Fin r →₀ ℕ) (hm : eliminable B I a m)
    (h : ∀ y, priority y < priority (x+m) → on_coordinates B I a (monomial y 1) ∈ U) :
    on_coordinates B I a (monomial (x+m) 1) ∈ U := by
  obtain ⟨p,hp,hm,hp'⟩ := hm
  have he : on_coordinates B I a (monomial x 1 * p) = 0 :=
    (equations B I a).mul_mem_left _ hp
  rw [p.as_sum,Finset.mul_sum,map_sum,← Finset.add_sum_erase _ _ hm,
    shifted_term,add_eq_zero_iff_eq_neg] at he
  have ht : p.coeff m • on_coordinates B I a (monomial (x+m) 1) ∈ U := by
    rw [he]
    apply U.neg_mem
    apply U.sum_mem
    intro y hy
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    rw [shifted_term]
    apply U.smul_mem
    apply h
    exact priority_shift x ((hp' y hy).lt_of_ne (fun h ↦ hne (priority_injective h)))
  exact (U.smul_mem_iff (mem_support_iff.mp hm)).mp ht

theorem eliminate (U : Submodule ℂ (GradedQuotient B I))
    (m z : Fin r →₀ ℕ) (hm : eliminable B I a m) (hz : m ≤ z)
    (h : ∀ y, priority y < priority z → on_coordinates B I a (monomial y 1) ∈ U) :
    on_coordinates B I a (monomial z 1) ∈ U := by
  have he := eliminate_add B I a U m (z-m) hm
  rw [tsub_add_cancel_of_le hz] at he
  exact he h

end BMSZ.Theory.MixedBound
