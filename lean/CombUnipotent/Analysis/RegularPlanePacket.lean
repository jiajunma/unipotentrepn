import CombUnipotent.Analysis.WeakRegular
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Compression of a Hilbert-valued compactly supported regular coefficient -/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open MeasureTheory
open scoped InnerProductSpace

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {r : ℕ}

theorem packet [FiniteDimensional ℂ Q] (w : Fin r → G → Q)
    (hw : ∀ i, Continuous (w i)) (K : Set G) (hK : IsCompact K)
    (hs : ∀ i x, x ∉ K → w i x = 0) :
    ∃ R : Packet G r, ∀ i j g, R.entry dg i j g =
      ∫ x, ⟪w i x,w j (g⁻¹*x)⟫_ℂ ∂dg := by
  let B := stdOrthonormalBasis ℂ Q
  let f := fun a i x ↦ ⟪B a,w i x⟫_ℂ
  have hf (a i) : Continuous (f a i) := continuous_const.inner (hw i)
  have ht (a i) : HasCompactSupport (f a i) :=
    HasCompactSupport.intro hK (fun x hx ↦ by simp [f,hs i x hx])
  refine ⟨⟨_,f,fun a i ↦ ⟨hf a i, ht a i⟩⟩,fun i j g ↦ ?_⟩
  have hi (a) : Integrable (fun x ↦ star (f a i x) * f a j (g⁻¹*x)) dg := by
    apply ((hf a i).star.mul ((hf a j).comp
      (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hK
    exact fun x hx ↦ by simp [f,hs i x hx]
  change (∑ a, ∫ x, star (f a i x) * f a j (g⁻¹*x) ∂dg) = _
  rw [← integral_finsetSum Finset.univ (fun a _ ↦ hi a)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (∑ a, (starRingEnd ℂ) ⟪B a,w i x⟫_ℂ * ⟪B a,w j (g⁻¹*x)⟫_ℂ) = _
  simp only [inner_conj_symm,B.sum_inner_mul_inner]

theorem compress (C : Set Q) (hc : IsCompact C) {ε : ℝ} (he : 0 < ε) :
    ∃ P : Submodule ℂ Q, ∃ _ : FiniteDimensional ℂ P,
      ∀ x ∈ C, ‖x - P.starProjection x‖ ≤ ε := by
  obtain ⟨s,_,hs,h⟩ := hc.finite_cover_balls he
  let P := Submodule.span ℂ s
  have : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite ℂ hs
  refine ⟨P,this,fun x hx ↦ ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (h hx)
  rw [Submodule.starProjection_minimal]
  have hu : ‖x-y‖ < ε := by simpa [Metric.mem_ball,dist_eq_norm] using hxy
  exact (ciInf_le (show BddBelow (Set.range (fun z : P ↦ ‖x-(z:Q)‖))
    from ⟨0,by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩)
    (⟨y,Submodule.subset_span hy⟩ : P)).trans hu.le

theorem error (P : Submodule ℂ Q) [FiniteDimensional ℂ P] (x y : Q) :
    ‖⟪P.orthogonalProjectionOnto x,P.orthogonalProjectionOnto y⟫_ℂ - ⟪x,y⟫_ℂ‖ ≤
      ‖x-P.starProjection x‖ * ‖y‖ := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.coe_orthogonalProjectionOnto_apply,norm_sub_rev,← inner_sub_left]
  exact norm_inner_le_norm _ _

end BMSZ.Analysis.Positive.RegularPlane
