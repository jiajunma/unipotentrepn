import CombUnipotent.Theory.GoodIntegralSchwartzTransport
import CombUnipotent.Theory.GoodIntegralSchwartzHeight
import CombUnipotent.Theory.GoodIntegralCompactDirections

/-! # Rapid decay from the finite graph of invariant derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : G →* (W →L[ℝ] W)}
  {D : Set (ℝ → G)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [CompleteSpace W] {u : V → G}

/-- All derivatives along the finitely many directions of one full
matrix chart, at all polynomial weights, control every word with
continuous compact parameters in the required uniform topology. -/
theorem rapid (hB : Continuous B) (hD : ∀ d ∈ D, Direction d)
    (hu : Extension.Product D u) (c : Extension.MatrixFrame B u)
    (z : jets (size B) D) : Rapid (size B) (fun g ↦ read (size B) D g z) := by
  have h : Extension.Product {d | Direction d} u :=
    CompactJet.enlarge hu (fun {d} hv ↦ hD d hv)
  obtain ⟨v,hv,hv',he⟩ := c.retract hB h.continuous h.zero (word_regular hB h)
  intro E _ _ _ K _ _ a ha n
  choose U hU hs using fun w ↦ majorant hB ha.inverse z w n
  have he' := word_smooth hu z ha.inverse hB hv hv' he (fun g ↦ (size B g : ℂ)^n) hU hs
  refine ⟨U [],he' [],fun x g k ↦ ?_⟩
  change U [] x g k = _ * z.val [] 0 (a x k * g)⁻¹
  rw [hs,mul_inv_rev]

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
