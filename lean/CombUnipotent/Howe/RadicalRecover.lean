import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.Howe.RadicalPullKernel
import CombUnipotent.Howe.RadicalPullWitness
import CombUnipotent.Howe.RadicalPullNonnegative
import CombUnipotent.Howe.RadicalPullCompare

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.Polar.Lie Analysis.RootDensity
open Analysis.Positive
open scoped ComplexConjugate

variable {X Y V G : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X} {N : HC s Y}
  {B : Analysis.Positive.Form X} {C : Analysis.Positive.Form Y}

/-- The form of a positive quotient determines exactly which original vectors are lost. -/
theorem quotient_form_test [Nontrivial Y]
    (p : HC.Projection M N) (C : Analysis.Positive.Form Y)
    (he : ∀ x y, conj (C y x) = C x y) (hp : ∀ y, y ≠ 0 → 0 < (C y y).re) :
    (pullForm p.p C).ker = p.p.ker ∧ (∃ x, 0 < (pullForm p.p C x x).re) ∧
      (∀ x, Nonnegative (pullForm p.p C x x)) ∧
      ((∀ x, x ≠ 0 → 0 < (pullForm p.p C x x).re) ↔ Function.Injective p.p) := by
  exact ⟨pull_kernel p.p hp, pull_witness p.p p.onto hp,
    pull_nonnegative p.p he hp, pull_strict_iff p.p he hp⟩

end BMSZ.AC.PositiveQuotient
