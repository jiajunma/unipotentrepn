import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.Howe.RadicalExists

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.Polar.Lie Analysis.RootDensity
open Analysis.Positive
open scoped ComplexConjugate

variable {X Y V G : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X} {N : HC s Y}
  {B : Analysis.Positive.Form X} {C : Analysis.Positive.Form Y}

/-- Nonvanishing of the original form is the exact nontriviality test. -/
theorem nonzero_iff_quotient (h : ∀ x, Nonnegative (B x x)) :
    B ≠ 0 ↔ Nontrivial (X ⧸ B.ker) := by
  classical
  constructor
  · intro hB
    by_contra hn
    haveI : Subsingleton (X ⧸ B.ker) :=
      not_nontrivial_iff_subsingleton.mp hn
    apply hB
    apply LinearMap.ext
    intro x
    have hx : x ∈ B.ker := by
      rw [← Submodule.Quotient.mk_eq_zero B.ker]
      exact Subsingleton.elim _ _
    have hx0 : B x = 0 := LinearMap.mem_ker.mp hx
    simpa using hx0
  · intro hn hB
    letI : Nontrivial (X ⧸ B.ker) := hn
    obtain ⟨x, hx⟩ := positive_of_nontrivial h
    rw [hB] at hx
    simp at hx

end BMSZ.AC.PositiveQuotient
