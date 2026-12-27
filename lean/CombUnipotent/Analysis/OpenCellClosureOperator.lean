import CombUnipotent.Analysis.OpenCellClosureSlopes

/-! # Passage from weak derivatives to continuous linear operators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [UniformSpace U]
  [IsUniformAddGroup U] [PolynormableSpace ℂ U] [CompleteSpace U]

variable [FirstCountableTopology U] [T2Space U]

omit [T2Space U] [PolynormableSpace ℂ U] in
theorem uniform_limit [ContinuousSMul ℂ U] (T : ℕ → U →L[ℂ] U) (L : U →ₗ[ℂ] U)
    (ht : ∀ u, Tendsto (fun n ↦ T n u) atTop (𝓝 (L u)))
    (p : Seminorm ℂ U) (hp : Continuous p) : Continuous (p ∘ L) := by
  have := frechet_baire U
  let q := fun n ↦ p.comp (T n).toLinearMap
  have hb : BddAbove (Set.range q) := by
    rw [Seminorm.bddAbove_range_iff]
    intro u
    exact ((hp.tendsto _).comp (ht u)).bddAbove_range
  have hc : Continuous (⨆ n, q n : Seminorm ℂ U) := by
    rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup q (fun n ↦ hp.comp (T n).continuous) hb
  change Continuous (p.comp L)
  apply Seminorm.continuous_of_le hc
  intro u
  exact le_of_tendsto ((hp.tendsto _).comp (ht u))
    (Eventually.of_forall fun n ↦ (le_ciSup hb n) u)

theorem operator (T : ℕ → U →L[ℂ] U)
    (ht : ∀ u, ∃ v, Tendsto (fun n ↦ T n u) atTop (𝓝 v)) :
    ∃ L : U →L[ℂ] U, ∀ u, Tendsto (fun n ↦ T n u) atTop (𝓝 (L u)) := by
  choose f hf using ht
  let L : U →ₗ[ℂ] U := {
    toFun := f
    map_add' := fun u v ↦ tendsto_nhds_unique (hf (u+v))
      (by simpa only [map_add] using (hf u).add (hf v))
    map_smul' := fun c u ↦ tendsto_nhds_unique (hf (c • u))
      (by simpa only [map_smul,RingHom.id_apply] using (hf u).const_smul c) }
  have h : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt,map_zero,(PolynormableSpace.withSeminorms ℂ U).tendsto_nhds]
    rintro ⟨p,hp⟩ ε hε
    have hc := uniform_limit T L hf p hp
    simp only [sub_zero]
    exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hε : p (L 0) < ε))
  exact ⟨⟨L,h⟩,hf⟩

def Weak (T : ℝ → U →L[ℂ] U) : Prop :=
  ∀ u, ∀ L : U →L[ℂ] ℂ, ContDiff ℝ 2 (fun t ↦ L (T t u))

theorem Weak.derivative {T : ℝ → U →L[ℂ] U} (h : Weak T) :
    ∃ D : U →L[ℂ] U, ∀ u, Tendsto (delta (fun t ↦ T t u)) atTop (𝓝 (D u)) :=
  operator (fun n ↦ (step n : ℂ)⁻¹ • (T (step n) - T 0)) (fun u ↦
    delta_limit (f := fun t ↦ T t u) (h u))

end Closure
end BMSZ.Analysis.OpenCell
