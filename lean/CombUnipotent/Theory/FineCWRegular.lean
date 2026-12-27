import CombUnipotent.Theory.FinePure
import CombUnipotent.Theory.GoodTowerSmooth
import CombUnipotent.Analysis.OpenCellCompactOrbits

/-! # Fine regularity from separate continuity of a Fréchet action -/

noncomputable section

namespace BMSZ.Theory.FineCW
open BMSZ.Orbit
open FineExterior (Regular)
open Analysis.SectionTen.InductionStep
open scoped Classical

variable {K G H : Type} [Group K] [Group G] [Group H]
    [TopologicalSpace K] {i : K →* G} {j : K →* H} {X : Action G} {Y : Action H}

theorem regular [CompactSpace K] (h : SmoothInduction.CompleteModel X)
    (hp : PolynormableSpace ℂ X.V) (hs : ∀ x, Continuous fun k ↦ X.act (i k) x) :
    Regular i X := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let := h.complete
  let := h.count
  let : (uniformity X.V).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace X.V := UniformSpace.pseudoMetricSpace X.V
  exact ⟨hp,inferInstance,h.complete,
    (Analysis.OpenCell.Compact.jointly (σ := (InducedUnitary.operators X).comp i)
      hs).comp continuous_swap⟩

/-- Closed subobjects inherit completeness and the compact action,
even for restriction to a different ambient group. -/
theorem closed (hx : Regular i X) (f : Y.V →L[ℂ] X.V) (hf : Topology.IsClosedEmbedding f)
    (he : ∀ k y, f (Y.act (j k) y) = X.act (i k) (f y)) : Regular j Y := by
  let := hx.poly
  let := hx.count
  have h : Topology.IsInducing f.toLinearMap := hf.isInducing
  refine ⟨h.polynormableSpace,h.pseudoMetrizableSpace,?_,?_⟩
  · let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
    let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
    let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
    let : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
    let := hx.complete
    exact (AddMonoidHom.isUniformInducing_of_isInducing hf.isInducing).completeSpace
      hf.isClosed_range.isComplete
  · apply hf.isInducing.continuous_iff.mpr
    exact (hx.action.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))).congr
      (fun p ↦ (he p.1 p.2).symm)

theorem summand (hx : Regular i X) (f : Y.V →L[ℂ] X.V) (p : X.V →L[ℂ] Y.V)
    (hl : Function.LeftInverse p f)
    (he : ∀ k y, f (Y.act (j k) y) = X.act (i k) (f y)) : Regular j Y :=
  closed hx f (hl.isClosedEmbedding p.continuous f.continuous) he

/-- Restrict the acting group along any given homomorphism. -/
theorem pull (f : H →* G) (hx : Regular (f.comp j) X) :
    Regular j (Langlands.pull f X) :=
  ⟨hx.poly,hx.count,hx.complete,hx.action⟩

/-- The carrier of the smooth representative can change by an actual
isomorphism without any extra continuity of its group coordinates. -/
theorem matched {Z : Action G} (hx : Regular i X) (m : Action.Match Z X) :
    Regular i Z :=
  closed hx m.f (GoodTower.equivalence m).toHomeomorph.isClosedEmbedding
    (fun k ↦ m.intertwines (i k))

end BMSZ.Theory.FineCW
