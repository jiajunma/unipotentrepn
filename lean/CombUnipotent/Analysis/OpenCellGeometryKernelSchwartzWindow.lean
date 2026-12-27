import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzAverage

/-! # Normalizing an inverse translate on a possibly nonunimodular subgroup -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
open ContDiff

variable {H S D Λ : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [Fintype Λ]
  {B : H →* (D →L[ℝ] D)} {η : S →* H}
  (e : OrthonormalBasis Λ ℝ D)

def radial (B : H →* (D →L[ℝ] D)) (h : H) : ℝ :=
  radius e (B h) + radius e (B h⁻¹)

omit [IsTopologicalGroup H] in
theorem proper_radial (hp : IsProperMap (graph B)) :
    IsProperMap (radial e B) := by
  have hc : Continuous (radial e B) := ((continuous_radius _).comp hp.continuous.fst).add
    ((continuous_radius _).comp hp.continuous.snd)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,fun s hs ↦ ?_⟩
  obtain ⟨C,hC⟩ := hs.bddAbove
  refine (hp.isCompact_preimage (isCompact_closedBall 0 C)).of_isClosed_subset
    (hs.isClosed.preimage hc) ?_
  intro h hm
  rw [Set.mem_preimage,mem_closedBall,dist_zero_right,graph,Prod.norm_mk]
  exact le_trans ((max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (add_le_add (norm_le_radius e _) (norm_le_radius e _))) (hC hm)

variable [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  (ds : Measure S) [ds.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ds] [ds.IsOpenPosMeasure]

omit [IsTopologicalGroup H] in
theorem normalized {t : H → ℝ} (ht : IsProperMap t) (he : IsProperMap η) :
    ∃ b : ℝ → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      ∀ r : S, (∫ s, b (t (η (s⁻¹ * r))) ∂ds) = 1 := by
  let T (s : S) := t (η s⁻¹)
  have hp : IsProperMap T := (ht.comp he).comp (Homeomorph.inv S).isProperMap
  let f : ContDiffBump (T 1) := ⟨1,2,one_pos,by norm_num⟩
  have hc : Continuous (fun s ↦ f (T s)) := f.continuous.comp hp.continuous
  have hs : HasCompactSupport (fun s ↦ f (T s)) :=
    HasCompactSupport.of_support_subset_isCompact (hp.isCompact_preimage f.hasCompactSupport)
      (fun _ hz ↦ subset_tsupport f hz)
  have hi := hc.integrable_of_hasCompactSupport (μ := ds) hs
  let c := ∫ s, f (T s) ∂ds
  have hpos : 0 < c := integral_pos_of_integrable_nonneg_ne_zero (x := 1) hc hi
    (fun _ ↦ f.nonneg) (by rw [f.one_of_mem_closedBall
      (mem_closedBall_self f.rIn_pos.le)]; exact one_ne_zero)
  let b (x : ℝ) : ℂ := (f x / c : ℝ)
  have hb : HasCompactSupport b :=
    HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun u hu ↦
      subset_tsupport f (fun h ↦ hu (by simp [b,h]))
  refine ⟨b,Complex.ofRealCLM.contDiff.comp ((f.contDiff (n := ⊤)).div_const c),hb,fun r ↦ ?_⟩
  have h : (∫ s, b (T s) ∂ds) = 1 := by
    unfold b
    rw [integral_complex_ofReal,integral_div,show (∫ s, f (T s) ∂ds) = c from rfl,
      div_self hpos.ne',Complex.ofReal_one]
  rw [← integral_mul_left_eq_self (μ := ds) (fun s ↦ b (T s)) r⁻¹] at h
  simpa only [T,mul_inv_rev,inv_inv] using h

end Packing
end BMSZ.Analysis.OpenCell.Induction
