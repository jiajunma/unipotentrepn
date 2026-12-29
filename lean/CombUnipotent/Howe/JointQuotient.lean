import CombUnipotent.Howe.SourceModerate
import CombUnipotent.Howe.ClosedImages
import CombUnipotent.Analysis.OpenCellGeometryOpen

/-!
# A simple target of a nonzero joint map is a Schwartz quotient

Fix just one nonvanishing source vector. Its coefficient map from
the oscillator is equivariant for the target group. The closed image
result and simplicity make it a surjection, hence an open quotient.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {U : Action A.G} {Y : Action S.G} (b : P.howePair.Joint U Y)

theorem joint_quotient (hb : b.Nonzero) (hy : CasselmanWallach P.target (operators Y))
    (sy : Y.Simple) :
    ∃ q : Model P.dim →L[ℂ] Y.V, Function.Surjective q ∧ IsOpenMap q := by
  have := hy.poly
  have := hy.separated
  have := hy.count
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := hy.complete
  have := OpenCell.frechet_baire Y.V
  obtain ⟨u,w,hw⟩ := hb
  let q : Model P.dim →L[ℂ] Y.V := ⟨b.B u,b.continuous_right u⟩
  have hq (g z) : q (P.targetOperators g z) = operators Y g (q z) := b.target_act g u z
  have hc := closed_image P.target P.target_moderate hy q hq
  have hs : Function.Surjective q := by
    have hi (g : S.G) (y) (h : y ∈ LinearMap.range q.toLinearMap) :
        Y.act g y ∈ LinearMap.range q.toLinearMap := by
      obtain ⟨z,rfl⟩ := h
      exact ⟨P.targetOperators g z,hq g z⟩
    rcases sy.2 (LinearMap.range q.toLinearMap) hc hi with e | e
    · exact (hw (show q w ∈ (⊥ : Submodule ℂ Y.V) from e ▸ LinearMap.mem_range_self _ w)).elim
    exact LinearMap.range_eq_top.mp e
  exact ⟨q,hs,OpenCell.open_of_surjective q hs⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
