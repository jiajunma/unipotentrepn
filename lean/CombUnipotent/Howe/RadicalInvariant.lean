import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.Howe.RadicalOrthogonal

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.Polar.Lie Analysis.RootDensity
open Analysis.Positive
open scoped ComplexConjugate

variable {X Y V G : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X} {N : HC s Y}
  {B : Analysis.Positive.Form X} {C : Analysis.Positive.Form Y}

/-- The radical of a nonnegative pair form is invariant under the full pair. -/
theorem invariant_radical (hs : Sheet s) (h : ∀ x, Nonnegative (B x x))
    (hk : ∀ k : s.realCompact, ∀ x y, B (M.K k.val x) (M.K k.val y) = B x y)
    (hl : ∀ a : real Q, ∀ x y,
      B (M.D (realInclusion Q a) x) y + B x (M.D (realInclusion Q a) y) = 0) :
    M.Invariant B.ker := by
  rw [ker_orthogonal (Analysis.Positive.hermitian h)]
  apply invariant_orthogonal hs
  · exact ⟨fun g x _ => by simp, fun a x _ => by simp⟩
  · exact hk
  · exact hl

end BMSZ.AC.PositiveQuotient
