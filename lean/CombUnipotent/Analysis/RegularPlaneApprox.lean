import CombUnipotent.Analysis.RegularPlanePacket

/-!
# Uniform approximation of matrix coefficients with arbitrary Hilbert multiplicity
-/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open MeasureTheory
open scoped InnerProductSpace

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {r : ℕ}

private theorem product (w : Fin r → G → Q) (hw : ∀ i, Continuous (w i))
    {K : Set G} (hK : IsCompact K) (hs : ∀ i x, x ∉ K → w i x = 0) (i j : Fin r) (g : G) :
    Integrable (fun x ↦ ⟪w i x,w j (g⁻¹*x)⟫_ℂ) dg := by
  apply ((hw i).inner ((hw j).comp
    (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hK
  exact fun x hx ↦ by simp [hs i x hx]

theorem approximate [T2Space G] (w : Fin r → G → Q)
    (hw : ∀ i, Continuous (w i)) (K : Set G) (hK : IsCompact K)
    (hs : ∀ i x, x ∉ K → w i x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ R : Packet G r, ∀ i j g, ‖R.entry dg i j g -
      ∫ x, ⟪w i x,w j (g⁻¹*x)⟫_ℂ ∂dg‖ ≤ ε := by
  let S := ⋃ i, w i '' K
  have hS : IsCompact S := isCompact_iUnion fun i ↦ hK.image (hw i)
  obtain ⟨B,hB⟩ := (hS.image continuous_norm).bddAbove
  have hu (i x) : ‖w i x‖ ≤ |B| := by
    by_cases hx : x ∈ K
    · have hz : w i x ∈ S := Set.mem_iUnion.mpr ⟨i,Set.mem_image_of_mem _ hx⟩
      exact (hB (Set.mem_image_of_mem _ hz) : ‖w i x‖ ≤ B).trans (le_abs_self B)
    · simp [hs i x hx]
  let M := |B| * dg.real K
  have hm : 0 ≤ M := by unfold M; positivity
  let δ := ε/(M+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨P,hP,hp⟩ := compress S hS hd
  let z := fun i x ↦ P.orthogonalProjectionOnto (w i x)
  have hz (i) : Continuous (z i) := P.orthogonalProjectionOnto.continuous.comp (hw i)
  have ht (i x) (hx : x ∉ K) : z i x = 0 := by simp [z,hs i x hx]
  obtain ⟨R,hR⟩ := packet dg z hz K hK ht
  refine ⟨R,fun i j g ↦ ?_⟩
  rw [hR,← integral_sub (product dg z hz hK ht i j g) (product dg w hw hK hs i j g)]
  have hi : Integrable (K.indicator (fun _ ↦ δ * |B|)) dg :=
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
  refine le_trans (norm_integral_le_of_norm_le hi (ae_of_all _ fun x ↦ ?_)) ?_
  · by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact (error P _ _).trans (mul_le_mul
        (hp _ (Set.mem_iUnion.mpr ⟨i,Set.mem_image_of_mem _ hx⟩)) (hu j _)
        (norm_nonneg _) hd.le)
    · simp [ht i x hx,hs i x hx,Set.indicator_of_notMem hx]
  · rw [integral_indicator hK.measurableSet,setIntegral_const,smul_eq_mul]
    calc
      _ = δ*M := by unfold M; ring
      _ ≤ δ*(M+1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ = ε := div_mul_cancel₀ _ (by positivity)

end BMSZ.Analysis.Positive.RegularPlane
