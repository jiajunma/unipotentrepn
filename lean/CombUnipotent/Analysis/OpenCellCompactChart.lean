import CombUnipotent.Analysis.OpenCellCompactTheorem
import CombUnipotent.Analysis.OpenCellGeometryKernelGramModel

/-! # Compactness of an orbit over one coordinate patch -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
open scoped InnerProductSpace
variable {G H S : Type*} [Group G] [Group H] [Group S]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [T2Space G] [T2Space H]
  {η : S →* H} {ι : G →* H} {θ : S → ℂ}
  {I X V : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {pr : H → X} {P : Bundle pr I V}

/-- Compactness over the image of any compact part of a bundle chart. -/
def LocalProper (P : Bundle pr I V) (f : G → X) : Prop :=
  ∀ i B, IsCompact B → IsCompact (f ⁻¹' ((pr ∘ P.lift i) '' B))

variable {U D : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}

omit [IsTopologicalGroup H] [T2Space G] [T2Space H] [FiniteDimensional ℝ V] in
theorem localProper (Q : Cosets P η θ) (hp : Continuous pr)
    (Y : Blocks A B ι η) (ha : IsProperMap (graph A)) (hb : Continuous (graph B))
    (hi : Continuous ι) : LocalProper P (fun g ↦ pr (ι g⁻¹)) := by
  let c := fun m : D →L[ℝ] D ↦ Y.p.comp (m.comp Y.j)
  let f := fun h ↦ (c (B h⁻¹),Y.J (c (B h⁻¹)))
  have hc : Continuous (fun h ↦ c (B h⁻¹)) :=
    continuous_const.clm_comp (hb.snd.clm_comp continuous_const)
  have hf : Continuous f := hc.prodMk (Y.J.continuous.comp hc)
  intro i W hw
  have hk := hw.image (hf.comp (Q.lift i))
  apply (ha.isCompact_preimage hk).of_isClosed_subset
    ((hw.image (P.projection i)).isClosed.preimage (hp.comp (hi.comp continuous_inv)))
  rintro g ⟨x,hx,he⟩
  obtain ⟨s,hs⟩ := (Q.quotient _ _).mp he
  refine ⟨x,hx,?_⟩
  change P.lift i x = η s * ι g⁻¹ at hs
  change f (P.lift i x) = graph A g
  simp only [f,c,hs,mul_inv_rev,← map_inv ι,← map_inv η,inv_inv,
    Y.compress,graph,Y.adjoint]

omit [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [IsTopologicalGroup G]
  [T2Space G] in
theorem LocalProper.shrink {f : G → X} (h : LocalProper P f)
    (hf : Continuous f) (i : I) (hi : f 1 ∈ P.U i)
    {U : Set G} (hu : IsOpen U) (he : ∀ g, f g = f 1 → g ∈ U) :
    ∃ r : ℝ, 0 < r ∧ (∀ g, f g ∈ P.U i → dist (P.z i (f g)) (P.z i (f 1)) < r → g ∈ U) := by
  let x := P.z i (f 1)
  let B := Metric.closedBall x 1
  have hb : IsCompact B := isCompact_closedBall _ _
  let C := f ⁻¹' ((pr ∘ P.lift i) '' B)
  have hc : IsCompact (C ∩ Uᶜ) := (h _ _ hb).inter_right hu.isClosed_compl
  have hn : (pr ∘ P.lift i) x ∉ f '' (C ∩ Uᶜ) := by
    rintro ⟨g,⟨_,hg⟩,hg'⟩
    exact hg (he g (hg'.trans (P.target _ _ hi)))
  have hh := (P.projection i).continuousAt.preimage_mem_nhds
    ((hc.image hf).isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨min r 1,lt_min hr one_pos,fun g hg ht ↦ ?_⟩
  by_contra h'
  have h₀ : g ∈ C := ⟨_,(lt_min_iff.mp ht).2.le,P.target i _ hg⟩
  exact hm (lt_min_iff.mp ht).1 ⟨g,⟨h₀,h'⟩,(P.target _ _ hg).symm⟩
end Compact
end BMSZ.Analysis.OpenCell
