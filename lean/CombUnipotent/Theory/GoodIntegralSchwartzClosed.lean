import CombUnipotent.Theory.GoodIntegralSchwartzGraph

/-! # Closedness of the Schwartz graph by scalar integration -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : G → ℝ} {D : Set (ℝ → G)}

private theorem closed_all {ι X : Type} [TopologicalSpace X] {s : X → ι → Prop}
    (h : ∀ i, IsClosed {x | s x i}) : IsClosed {x | ∀ i, s x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

/-- The integration identity only acts on the coordinate at weight zero.
Thus continuity of the height is not involved in closedness. -/
theorem jets_closed (hD : ∀ d ∈ D, Direction d) :
    IsClosed (jets r D : Set (List ↥D → ℕ → G →ᵇ ℂ)) := by
  change IsClosed {z : List ↥D → ℕ → G →ᵇ ℂ |
    (∀ w n a, z w n a = (r a⁻¹ : ℂ)^n * z w 0 a) ∧
    ∀ w (d : D) (a : G), HasDerivAt (fun t ↦ z w 0 (a*d.val t)) (z (d::w) 0 a) 0}
  rw [Set.ofPred_and]
  refine IsClosed.inter ?_ ?_
  · exact closed_all fun w ↦ closed_all fun n ↦ closed_all fun a ↦
      isClosed_eq (by fun_prop) (by fun_prop)
  · refine closed_all fun w ↦ closed_all fun d ↦ ?_
    have he (f g : G →ᵇ ℂ) :
        (∀ a, HasDerivAt (fun t ↦ f (a*d.val t)) (g a) 0) ↔
        ∀ a : G, ∀ t : ℝ, f (a*d.val t) - f a = ∫ s in (0:ℝ)..t, g (a*d.val s) :=
      CompactJet.line_identity f.toContinuousMap g.toContinuousMap (hD _ d.prop)
    simp_rw [he]
    refine closed_all fun a ↦ closed_all fun t ↦ ?_
    have hd := (hD _ d.prop).cont
    exact isClosed_eq (by fun_prop) (by fun_prop)

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
