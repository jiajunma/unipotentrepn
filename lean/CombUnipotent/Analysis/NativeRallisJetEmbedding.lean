import CombUnipotent.Analysis.NativeRallisJetSmoothing

/-! # Strict injections from a finite length smooth module to a smooth target -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace InducedEstimate
variable {U : ClassicalGroup} {d : U.CoverData}
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  {π : U.G →* (E →L[ℂ] E)} {σ : U.G →* (F →L[ℂ] F)}

/-- The target only needs a single continuous norm with a continuous
translation bound, strong continuity and two weak derivatives on lines. -/
theorem closed (a : CasselmanWallach d π)
    (hs : ∀ x, Continuous fun g ↦ σ g x)
    (hw : OpenCell.Closure.WeakOn σ {p | Direction p})
    (p : BMSZ.Howe.Scale.Controlled σ) (hp : ∀ x, p.p x = 0 → x = 0)
    (T : E →L[ℂ] F) (hi : Function.Injective T)
    (he : ∀ g x, T (π g x) = σ g (T x)) :
    IsClosed (Set.range T) := by
  have := a.poly
  have := a.count
  have := a.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  let c := coordinates d
  obtain ⟨D,hD⟩ := c.axes.generators a.toSmoothModerate
  choose B hB using fun j ↦ generator (π := σ) (c.dir (axis j)) (hw _ (c.dir _))
  have h (q : BMSZ.Howe.Scale.Controlled π) : PowerBound T p q D := by
    have hx : FixedBounds (.id ℂ E) (p.pull T he) q D :=
      fixed_bound c.axes a hD T hi he p hp q
    exact polynomial_bound a a.toSmoothModerate (.id ℂ E) (fun _ _ ↦ rfl)
      (p.pull T he) q hD hx
  have hu := induced_topology T (controlled a.toSmoothModerate) p h
    (smoothing c a.strong hD (controlled a.toSmoothModerate)) (target_smoothing c hs hB)
    (fun r x ↦ (Window.unit c).natural a.strong hs T he r (profile _ 1 one_pos).f x)
  exact hu.isComplete_range.isClosed

end InducedEstimate
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
