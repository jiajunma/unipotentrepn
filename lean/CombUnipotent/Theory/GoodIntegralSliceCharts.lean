import CombUnipotent.Theory.GoodIntegralSliceFormula

/-! # Open domains and smoothness in matrix parameters -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {B : G →* (D →L[ℝ] D)}
  {S : Subgroup G} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Section
variable (p : Section B S E)

theorem open_domain (i : G) : IsOpen (p.domain i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨_,_,h⟩ := p.local_formula i (y := p.lift i x) ⟨x,rfl⟩
  change p.domain i ∈ 𝓝 (pr S (p.lift i x))
  rw [← pr_open.map_nhds_eq pr_continuous.continuousAt,Filter.mem_map]
  exact h.mono fun _ hg ↦ hg.1

theorem continuousOn (hb : Continuous B) (i : G) : ContinuousOn (p.z i) (p.domain i) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨f,hf,h⟩ := p.local_formula i (y := p.lift i x) ⟨x,rfl⟩
  apply ContinuousAt.continuousWithinAt
  have he : (p.z i ∘ pr S) =ᶠ[𝓝 (p.lift i x)] (f ∘ B) := h.mono fun _ hg ↦ hg.2
  have ht := (hf.continuousAt.comp hb.continuousAt).congr he.symm
  change Tendsto (p.z i) (𝓝 (pr S (p.lift i x))) _
  rw [← pr_open.map_nhds_eq pr_continuous.continuousAt,Filter.tendsto_map'_iff]
  exact ht

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → G}

theorem regular (i : G) {x : X} (ha : ContinuousAt a x)
    (hb : ContDiffAt ℝ ∞ (B ∘ a) x) (hx : pr S (a x) ∈ p.domain i) :
    ContDiffAt ℝ ∞ (fun t ↦ p.z i (pr S (a t))) x := by
  obtain ⟨_,hf,h⟩ := p.local_formula i hx
  apply (hf.comp x hb).congr_of_eventuallyEq
  exact (ha.tendsto.eventually h).mono fun _ hg ↦ hg.2

theorem lift_continuous (i : G) : Continuous (p.lift i) :=
  p.cont.mul continuous_const

omit [IsTopologicalGroup G] in
theorem lift_smooth (i : G) : ContDiff ℝ ∞ (graph B ∘ p.lift i) := by
  simp only [graph,Function.comp_def,lift,mul_inv_rev,map_mul]
  exact (p.smooth.fst.mul contDiff_const).prodMk (contDiff_const.mul p.smooth.snd)

end Section

end Slice

end BMSZ.Theory.GoodIntegral.Directional
