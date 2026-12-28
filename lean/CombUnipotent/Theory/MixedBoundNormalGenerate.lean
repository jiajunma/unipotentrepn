import CombUnipotent.Theory.MixedBoundNormalCodes

/-! # A uniform family of spanning sets for the truncated quotient -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ}
  (b : Basis (Fin r) ℂ (Module.End ℂ B.V)) {d : ℕ}


def code_value {N n : ℕ} (c : Code r d N n) : GradedQuotient B I :=
  on_coordinates B I b.coord (monomial (decoded c) 1)

theorem generators (h : Restricted B I b.coord d) :
    ∃ N : ℕ, ∀ n : ℕ, truncation B I (n+1) ≤
      Submodule.span ℂ (Set.range (code_value B I b (d := d) (N := N) (n := n))) := by
  obtain ⟨N,hN⟩ := threshold B I b.coord h
  refine ⟨N,fun n ↦ ?_⟩
  apply test_truncation B I b
  apply bounded_induction
  intro m hm ih
  by_cases hc : Fintype.card (Large N m) ≤ d
  · obtain ⟨c,rfl⟩ := encodable m hm hc
    exact Submodule.subset_span ⟨c,rfl⟩
  obtain ⟨s,hs⟩ := large_embedding m (lt_of_not_ge hc)
  obtain ⟨z,hz,hz',hz''⟩ := hN s
  apply eliminate B I b.coord _ z m hz _ ih
  intro i
  by_cases hi : i ∈ Set.range s
  · exact (Finsupp.le_degree i z).trans (hz''.trans (hs i hi).le)
  rw [hz' i hi]
  exact Nat.zero_le _


theorem constrained (h : Restricted B I b.coord d) : Growth I d := by
  obtain ⟨N,hN⟩ := generators B I b h
  apply (growth_iff B I d).mpr
  refine ⟨Fintype.card (Labels r d N),fun n ↦ ?_⟩
  rw [← rank_truncation B I]
  let f : Code r d N n → GradedQuotient B I := code_value B I b
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range f)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range f)
  apply (Submodule.finrank_mono (hN n)).trans
  apply (finrank_span_le_card (Set.range f)).trans
  rw [Set.toFinset_card]
  apply (Fintype.card_range_le f).trans
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,le_refl]

end BMSZ.Theory.MixedBound
