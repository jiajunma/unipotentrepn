import CombUnipotent.Howe.PositiveRadicalMap

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.Polar.Lie Analysis.RootDensity
open Analysis.Positive
open scoped ComplexConjugate

variable {X Y V G : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X} {N : HC s Y}
  {B : Analysis.Positive.Form X} {C : Analysis.Positive.Form Y}

/-- The descended form is invariant under the full real compact preimage. -/
theorem descended_compact (hi : M.Invariant B.ker) (h : ∀ x, Nonnegative (B x x))
    (hk : ∀ k : s.realCompact, ∀ x y, B (M.K k.val x) (M.K k.val y) = B x y) :
    ∀ k : s.realCompact, ∀ x y,
      descended h ((HC.quotient hi).K k.val x) ((HC.quotient hi).K k.val y) = descended h x y := by
  intro k z w
  obtain ⟨x, rfl⟩ := B.ker.mkQ_surjective z
  obtain ⟨y, rfl⟩ := B.ker.mkQ_surjective w
  rw [← (HC.projection hi).compact k.val x, ← (HC.projection hi).compact k.val y,
    descended_mk, descended_mk]
  exact hk k x y

end BMSZ.AC.PositiveQuotient
