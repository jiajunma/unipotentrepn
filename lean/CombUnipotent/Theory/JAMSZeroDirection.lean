import CombUnipotent.Theory.JAMSScalarAction

/-! # Actions whose differential vanishes on all Lie generators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis UniversalEnvelopingAlgebra SplitCenter

/-- Differentiating a translated coefficient uses the same witness as the
original coefficient. Only separation by the dual is needed on the space. -/
theorem zero_on_direction {G : Type} [Group G] [TopologicalSpace G]
    {n : ℕ} {f : Family} {m : G → Mat n} {X : Action G} [SeparatingDual ℂ X.V]
    {d : f.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates m X d)
    (hz : ∀ x : f.Lie n, d (ι ℂ x) = 0) (c : ℝ → G)
    (hc : OpenCell.Compact.Direction c) (t : ℝ) : X.act (c t) = 1 := by
  obtain ⟨x, _, hder⟩ := hd c hc
  refine operator_of_coefficients X c hc.zero ?_ t
  intro v L
  refine constant_coefficient (fun t ↦ L (X.act (c t) v)) ?_
  intro s
  apply derivative_from_shift
  rw [← coefficient_shift X c hc.add v L s]
  simpa only [hz x, LinearMap.zero_apply, map_zero] using hder (X.act (c s) v) L

/-- The original type A category supplies separation of vectors. -/
theorem specialA_zero_on_direction {G : Type} [Group G] [TopologicalSpace G]
    {n : ℕ} {m : G → Mat n} {xs : DualPart} {X : Action G}
    (h : SpecialA m xs X) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates m X d) (hz : ∀ x : Family.linear.Lie n, d (ι ℂ x) = 0)
    (c : ℝ → G) (hc : OpenCell.Compact.Direction c) (t : ℝ) : X.act (c t) = 1 := by
  obtain ⟨_, _, _, hcw, _⟩ := h
  have : PolynormableSpace ℂ X.V := hcw.1
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  exact zero_on_direction hd hz c hc t

end BMSZ.Theory.Paper.JAMS
