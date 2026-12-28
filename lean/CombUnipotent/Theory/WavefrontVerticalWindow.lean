import CombUnipotent.Theory.WavefrontVerticalExpansion
import CombUnipotent.Theory.WavefrontColumnDelta

/-! # One compact Levi window for the two families of exponential tests -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)
open Column
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {H : ClassicalSpace V} (w : TraceTests u) {I : Type}
    (π : I → Action (Levi u)) (ρ : I → Action U.G)

theorem test_window (hs : ∀ f : w.source.test, HasCompactSupport f.val)
    (X : Tests H w.source) (Y : Tests H w.target) :
    ∃ S : Set (Levi u), IsCompact S ∧ Window (w.parabolic u π ρ) X Y S := by
  have hX : HasCompactSupport X.amp := hs ⟨X.amp,X.amplitude⟩
  have hY : HasCompactSupport Y.amp := w.compact ⟨Y.amp,Y.amplitude⟩
  obtain ⟨L,N,hL,_,h⟩ := support_window u hY.isCompact
  refine ⟨tsupport X.amp ∪ L,hX.isCompact.union hL,fun l hl ↦ ?_⟩
  constructor
  · by_contra hn
    exact hl (Or.inl (subset_tsupport _ hn))
  intro k n
  by_contra hn
  exact hl (Or.inr (h k l n (subset_tsupport _ hn)).1)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
