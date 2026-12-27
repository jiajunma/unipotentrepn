import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzLevi

/-! # Openness of the intermediate projection and descent of the two actions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {H S I Y₀ V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group S] [TopologicalSpace Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}

omit [IsTopologicalGroup H] [TopologicalSpace H] [Group H] in
theorem projection_surjective (P : Bundle pr I V) : Function.Surjective pr := by
  intro y
  obtain ⟨i,hi⟩ := P.cover y
  exact ⟨_,P.target i _ hi⟩

namespace Cosets
variable (Q : Cosets P η θ)

include Q in
theorem projection_open : IsOpenMap pr := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := P.cover (pr x)
  obtain ⟨s,hs⟩ := Q.exists_coord i hi
  have hu := (P.isOpen i).mem_nhds hi
  have hc : ContinuousAt (fun z ↦ η s * P.lift i (P.z i z)) (pr x) :=
    continuousAt_const.mul ((Q.lift i).continuousAt.comp ((P.coord i).continuousAt hu))
  have hm : η s * P.lift i (P.z i (pr x)) ∈ U := hs ▸ hx
  filter_upwards [hu,hc (hU.mem_nhds hm)] with z hz ht
  exact ⟨_,ht,(Q.left _ _).trans (P.target _ _ hz)⟩

include Q in
theorem descend {X : Type*} [TopologicalSpace X] (hp : Continuous pr)
    (f : X → H → H) (hc : Continuous (fun z : X × H ↦ f z.1 z.2))
    (hf : ∀ x s y, pr (f x (η s * y)) = pr (f x y)) :
    ∃ a : X → Y₀ → Y₀, Continuous (fun z : X × Y₀ ↦ a z.1 z.2) ∧
      ∀ x y, pr (f x y) = a x (pr y) := by
  choose L hL using projection_surjective P
  let a (x : X) (y : Y₀) := pr (f x (L y))
  have ha (x y) : pr (f x y) = a x (pr y) := by
    obtain ⟨s,hs⟩ := (Q.quotient (L (pr y)) y).mp (hL (pr y))
    exact ((congrArg (fun t ↦ pr (f x t)) hs).trans (hf _ _ _)).symm
  refine ⟨a,?_,ha⟩
  have hq : IsQuotientMap (Prod.map (id : X → X) pr) :=
    (IsOpenMap.id.prodMap Q.projection_open).isQuotientMap (continuous_id.prodMap hp) (by
      rintro ⟨x,y⟩; exact ⟨(x,L y),Prod.ext rfl (hL y)⟩)
  exact hq.continuous_iff.mpr ((hp.comp hc).congr (fun z ↦ ha z.1 z.2))

end Cosets
end Packing
end BMSZ.Analysis.OpenCell.Induction
