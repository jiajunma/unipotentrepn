import CombUnipotent.Theory.MixedBoundNormalWords

/-! # Every truncated class is a sum of monomials of bounded degree -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ}
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds.Weak
variable (b : Basis (Fin r) ℂ (Module.End ℂ B.V))


theorem polynomial_lift (n k : ℕ) (hk : k ≤ n+1) (z : GradedQuotient B I)
    (hz : z ∈ truncation B I k) : represented B I b n z := by
  induction k generalizing z with
  | zero =>
    rw [truncation,Submodule.mem_bot] at hz
    exact ⟨0,by simp,hz.trans (map_zero _).symm⟩
  | succ k ih =>
    rw [truncation,Submodule.mem_sup] at hz
    obtain ⟨y,hy,_,⟨x,rfl⟩,rfl⟩ := hz
    apply represented_add B I b (ih (by omega) y hy)
    obtain ⟨p,hp,he⟩ := word_lift B I b k x.val x.prop
    exact ⟨p,hp.trans (by omega),he⟩

theorem test_truncation (n : ℕ) (U : Submodule ℂ (GradedQuotient B I))
    (h : ∀ m : Fin r →₀ ℕ, Finsupp.degree m ≤ n →
      on_coordinates B I b.coord (monomial m 1) ∈ U) : truncation B I (n+1) ≤ U := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := polynomial_lift B I b n _ le_rfl z hz
  rw [p.as_sum,map_sum]
  apply U.sum_mem
  intro m hm
  have he : Finsupp.degree m ≤ p.totalDegree := le_totalDegree hm
  simpa only [← map_smul,smul_eq_mul,mul_one] using
    (U.smul_mem (p.coeff m) (h m (he.trans hp)))

end BMSZ.Theory.MixedBound
