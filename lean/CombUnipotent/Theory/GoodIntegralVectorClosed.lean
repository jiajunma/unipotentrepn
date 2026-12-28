import CombUnipotent.Theory.GoodIntegralVectorGraph

/-! # Closure of the derivative graph for a noncompact base -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional.VectorGraph

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  {D : Set (ℝ → H)} {S : Subgroup H} {θ : S → ℂ}

private theorem closed_family {I Y : Type} [TopologicalSpace Y] {r : Y → I → Prop}
    (h : ∀ i, IsClosed {x | r x i}) : IsClosed {x | ∀ i, r x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

omit [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E] in
theorem edge (f g : C(H,E)) (l : E →L[ℂ] ℂ) {d : ℝ → H} (hd : Direction d) :
    (∀ y : H, HasDerivAt (fun t ↦ l (f (y*d t))) (l (g y)) 0) ↔
    ∀ y : H, ∀ t : ℝ, l (f (y*d t)) - l (f y) =
      ∫ s in (0:ℝ)..t, l (g (y*d s)) :=
  CompactJet.line_identity ⟨_,l.continuous.comp f.continuous⟩
    ⟨_,l.continuous.comp g.continuous⟩ hd

theorem closed [LocallyCompactSpace H] (hd : ∀ d ∈ D, Direction d) :
    IsClosed (graph E D S θ : Set (List ↥D → C(H,E))) := by
  change IsClosed {z : List ↥D → C(H,E) |
    (∀ s y, θ s • z [] (S.subtype s⁻¹ * y) = z [] y) ∧
    ∀ w (d : D) (l : E →L[ℂ] ℂ) (y : H),
      HasDerivAt (fun t ↦ l (z w (y * d.val t))) (l (z (d::w) y)) 0}
  rw [Set.ofPred_and]
  refine IsClosed.inter ?_ ?_
  · exact closed_family fun s ↦ closed_family fun y ↦
      isClosed_eq (by fun_prop) (by fun_prop)
  · refine closed_family fun w ↦ closed_family fun d ↦ closed_family fun l ↦ ?_
    simp_rw [edge _ _ _ (hd _ d.prop)]
    refine closed_family fun y ↦ closed_family fun t ↦ ?_
    have hc := (hd _ d.prop).cont
    exact isClosed_eq (by fun_prop) (by fun_prop)

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
