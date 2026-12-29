import CombUnipotent.Howe.InjectiveLength
import CombUnipotent.Howe.RealCharts

/-!
# Fixed derivative bounds on a smooth subrepresentation

All coordinates are those of the given finite cover. Choose the
continuous orbit norm once on the ambient representation. No bound
on the growth of the comparison constant with the scale is used here.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open scoped Matrix.Norms.Operator

variable {A : ClassicalGroup} {δ : A.CoverData}
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}

theorem fixed_comparison (a : SmoothModerate A π) (b : CasselmanWallach δ σ)
    (T : E →L[ℂ] F) (hi : Function.Injective T) (he : ∀ g x, T (π g x) = σ g (T x)) :
    ∃ (p : Controlled σ) (D : Fin (rank A) → E →L[ℂ] E),
      (∀ x, p.p x = 0 → x = 0) ∧ (∀ j, Generates π ((coordinates δ).d j) (D j)) ∧
      ∀ (q : Controlled π) (R : ℝ), 0 ≤ R → ∃ C : ℝ, 0 < C ∧
        ∀ x, (∀ j, q.p (D j x) ≤ R * q.p x) → q.p x ≤ C * p.p (T x) := by
  obtain ⟨p, hp⟩ := orbit_norm b
  obtain ⟨D, hD⟩ := (coordinates δ).axes.generators a
  exact ⟨p, D, hp, hD, fixed_bound (coordinates δ).axes (injective_length a b T hi he)
    hD T hi he p hp⟩

end BMSZ.Howe.Scale
