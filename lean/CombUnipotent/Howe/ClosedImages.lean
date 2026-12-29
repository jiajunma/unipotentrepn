import CombUnipotent.Howe.PolynomialBound
import CombUnipotent.Howe.RelationQuotient

/-!
# Strict projections for the native real categories

Both the projection of an arbitrary closed invariant relation and the
image of a single equivariant map use the same kernel quotient. The
domain of the single map need only be smooth of moderate growth.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.Scale

variable {S : ClassicalGroup} (d : S.CoverData)

theorem closed_injections : ClosedInjections d := by
  intro E F _ _ _ _ _ _ _ _ π σ a b T hi he
  exact closed_injection a b T hi he

theorem closed_image {E F : Type} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {π : S.G →* (E →L[ℂ] E)} {σ : S.G →* (F →L[ℂ] F)}
    (a : SmoothModerate S π) (b : CasselmanWallach d σ)
    (T : E →L[ℂ] F) (he : ∀ g x, T (π g x) = σ g (T x)) :
    IsClosed (Set.range T) :=
  ClosedInjections.closed (closed_injections d) a b T he

theorem strict_projections : (smoothCategory d).StrictProjections :=
  ClosedInjections.projections (closed_injections d)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
