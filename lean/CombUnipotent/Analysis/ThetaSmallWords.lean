import CombUnipotent.Analysis.ThetaEquicontinuous
import CombUnipotent.Theory.GoodOscillatorSkew

/-!
# Uniform estimates in compact coordinates

Keep the prescribed list of axes throughout the inverse function argument.
The sum of the absolute coordinate values bounds the total displacement.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open OpenCell.Compact Theory.GoodOscillator Filter Topology NormedSpace ContinuousLinearMap
open scoped Classical

variable {I K M : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T1Space K]
  [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M]
  (T : K →* M) (V : Submodule ℝ M) (line : I → ℝ → K)
  (v : I → V) (L : I → V →L[ℝ] ℝ)

omit [T1Space K] [IsTopologicalGroup K] in
theorem coordinate_product (hp : ∀ i, Direction (line i))
    (he : ∀ i t, T (line i t) = exp (t • (v i : M))) (s : Finset I) :
    ∃ u : V → K, Extension.Product {d | Direction d} u ∧
      HasStrictFDerivAt (T ∘ u) (∑ i ∈ s,(toSpanSingleton ℝ (v i).val).comp (L i)) 0 ∧
      ∀ f : K → ℂ, ∀ c : ℝ, Controlled line f c →
        ∀ z, ‖f (u z) - f 1‖ ≤ c * ∑ i ∈ s, ‖L i z‖ := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 1,Extension.Product.unit,?_,by simp⟩
    rw [Finset.sum_empty]
    exact hasStrictFDerivAt_const _ _
  | insert i s hi ih =>
    obtain ⟨u,hu,hdu,hd⟩ := ih
    refine ⟨fun z ↦ u z * line i (L i z),hu.step (hp i) (hp i) (L i),?_,?_⟩
    · have := FiniteDimensional.completeSpace ℝ M
      have hx : HasStrictDerivAt (fun t : ℝ ↦ exp (t • (v i : M))) (v i).val (L i 0) := by
        simpa only [map_zero,zero_smul,NormedSpace.exp_zero,one_mul] using!
          hasStrictDerivAt_exp_smul_const (v i).val (0:ℝ)
      have hm : T ∘ (fun z ↦ u z * line i (L i z)) =
          (T ∘ u)*(fun z ↦ exp (L i z • (v i : M))) :=
        funext fun z ↦ (map_mul _ _ _).trans (congrArg (T (u z) * ·) (he _ _))
      rw [hm, Finset.sum_insert hi,add_comm]
      apply (hdu.mul' (hx.hasStrictFDerivAt.comp _ (L i).hasStrictFDerivAt)).congr_fderiv
      simp only [Function.comp_apply,hu.zero,map_one,map_zero,zero_smul,NormedSpace.exp_zero,
        one_smul,MulOpposite.op_one]
      rw [add_comm]
    intro f c h z
    rw [Finset.sum_insert hi,mul_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f (u z)) _).trans
      (add_le_add (h i (u z) (L i z)) (hd f c h z))

variable [Fintype I]

theorem small_words (hc : Continuous T) (hk : {g | T g = 1}.Finite)
    (hr : ∀ g, T g - T g⁻¹ ∈ V) (hp : ∀ i, Direction (line i))
    (he : ∀ i t, T (line i t) = exp (t • (v i : M)))
    (hv : ∀ z, ∑ i, L i z • v i = z) : SmallWords line := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨u,hu,hdu,hd⟩ := coordinate_product T V line v L hp he Finset.univ
  have hl : (∑ i,(toSpanSingleton ℝ (v i).val).comp (L i)) = V.subtypeL := by
    apply ContinuousLinearMap.ext
    intro z
    have hm (s : Finset I) : (∑ i ∈ s,(toSpanSingleton ℝ (v i).val).comp (L i)) z =
        V.subtype (∑ i ∈ s,L i z • v i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi,add_apply,map_add,ih]
        rfl
    rw [hm,hv]
    rfl
  obtain ⟨C⟩ := skew_frame T V hc hk hr hu.zero (hdu.congr_fderiv hl)
  have hs : HasStrictFDerivAt (skew : M → M) (ContinuousLinearMap.id ℝ M) (T 1) := by
    rw [map_one]
    exact skew_derivative
  obtain ⟨w,hw,hwc,hwu,_⟩ := C.inverse (hs.continuousAt.comp hc.continuousAt)
    hu.continuous.continuousAt hu.zero
  intro ε hε
  have h₀ : Continuous (fun z ↦ ∑ i, ‖L i z‖) :=
    continuous_finsetSum _ fun i _ ↦ (L i).continuous.norm
  have hw' : ∀ᶠ k in 𝓝 (1:K), ∑ i, ‖L i (w k)‖ < ε :=
    (h₀.continuousAt.comp hwc).eventually (gt_mem_nhds (by simpa [hw] using hε))
  refine ⟨_,inter_mem hwu hw',fun f c hpos hf k h ↦ ?_⟩
  have e := hd f c hf (w k)
  rw [h.1] at e
  exact e.trans (mul_le_mul_of_nonneg_left (le_of_lt h.2) hpos)

end BMSZ.Analysis.SectionTen.HarishChandra
