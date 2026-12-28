import CombUnipotent.Theory.GoodIntegralVectorUniform

/-! # The compact-open seminorms on vector-valued functions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical Uniformity

namespace Directional.VectorGraph

variable {H T E : Type} [TopologicalSpace H] [TopologicalSpace T] [CompactSpace T]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E]
  (p : Projective.Index E) (a : T → H) (ha : Continuous a)

def pointNorm (t : T) : Seminorm ℂ C(H,E) :=
  p.val.comp (ContinuousMap.evalCLM ℂ (M := E) (a t)).toLinearMap

def compactNorm : Seminorm ℂ C(H,E) := ⨆ t, pointNorm p a t

include ha in
theorem pointBound : BddAbove (Set.range (pointNorm p a)) := by
  rw [Seminorm.bddAbove_range_iff]
  intro f
  exact (isCompact_range (p.prop.comp (f.continuous.comp ha))).bddAbove

include ha in
theorem compactNorm_value (f : C(H,E)) :
    compactNorm p a f = ⨆ t, p.val (f (a t)) := by
  unfold compactNorm
  rw [Seminorm.coe_iSup_eq (pointBound p a ha),iSup_apply]
  rfl

include ha in
theorem compactNorm_continuous : Continuous (compactNorm p a) := by
  let g : C(E,ℝ) := ⟨p.val,p.prop⟩
  let q : C(T,H) := ⟨a,ha⟩
  let r (f : C(H,E)) := g.comp (f.comp q)
  have hr : Continuous r := g.continuous_postcomp.comp (q.compCLM ℂ E).continuous
  apply hr.norm.congr
  intro f
  rw [compactNorm_value p a ha,ContinuousMap.norm_eq_iSup_norm]
  exact iSup_congr fun t ↦ Real.norm_of_nonneg (apply_nonneg p.val (f (a t)))

theorem compactNorm_topology {J : Type} (b : J → T → H)
    (hb : ∀ j, Continuous (b j))
    (cover : ∀ s : Set H, IsCompact s → ∃ j, s ⊆ Set.range (b j)) :
    WithSeminorms (fun i : J × Projective.Index E ↦ compactNorm i.2 (b i.1)) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun i ↦ tendsto_iff_comap.mp ?_) ?_
  · exact (compactNorm_continuous i.2 _ (hb i.1)).tendsto' _ _ (map_zero _)
  have hu : (𝓤 E).HasBasis (fun p : Seminorm ℂ E ↦ Continuous p)
      (fun p ↦ {z : E × E | z.2 - z.1 ∈ p.ball 0 1}) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact (PolynormableSpace.hasBasis_zero_ball ℂ E).comap _
  intro t ht
  rw [nhds_eq_comap_uniformity] at ht
  obtain ⟨⟨K,p⟩,⟨hK,hp⟩,h⟩ :=
    (hu.compactConvergenceUniformity.comap (Prod.mk (0 : C(H,E)))).mem_iff.mp ht
  obtain ⟨j,hj⟩ := cover K hK
  let q : Projective.Index E := ⟨p,hp⟩
  apply mem_iInf_of_mem (j,q)
  refine mem_comap.mpr ⟨Set.Iio 1,gt_mem_nhds one_pos,fun f hf ↦ h ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := hj hy
  have hle : p (f (b j x)) ≤ compactNorm q (b j) f :=
    by
      rw [compactNorm_value q _ (hb j)]
      exact le_ciSup (isCompact_range (hp.comp (f.continuous.comp (hb j)))).bddAbove x
  change f (b j x) - (0 : E) ∈ p.ball 0 1
  rw [sub_zero]
  exact p.mem_ball_zero.mpr (hle.trans_lt hf)

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
