import CombUnipotent.Analysis.StarGenerationScalar

/-! # Separation by compact finite functionals -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay
open MeasureTheory Filter Topology QuotientDual OpenCell.Kernels
open scoped ComplexConjugate

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

/-- Compact finite kernels approximate continuous, nonnegative tests
by squares. Hence they detect a strict inequality at a single point. -/
theorem positive_kernel {a : K → ℂ} (ha : Continuous a) (h : 0 < (a 1).re)
    (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] :
    ∃ κ : K → ℝ, Continuous κ ∧ (∀ k, 0 ≤ κ k) ∧ FiniteKernel (fun k ↦ (κ k:ℂ)) ∧
      0 < (∫ k, κ k * (a k).re ∂dk) := by
  let p : C(K,ℂ) := ⟨fun k ↦ ((max 0 (a k).re : ℝ):ℂ),by fun_prop⟩
  let sq (f : C(K,ℂ)) := f * star f
  let φ (f : C(K,ℂ)) := (∫ k, sq f k * a k ∂dk).re
  have he (f) : φ f = ∫ k, ‖f k‖ ^ 2 * (a k).re ∂dk := by
    have hi : Integrable (fun k ↦ sq f k * a k) dk := ((sq f).continuous.mul ha).integrable_of_hasCompactSupport (μ := dk)
      (HasCompactSupport.of_compactSpace _)
    change RCLike.re (∫ k, sq f k * a k ∂dk) = _
    rw [← integral_re hi]
    exact integral_congr_ae (ae_of_all _ fun k ↦ by
      change (f k * conj (f k) * a k).re = _
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero])
  have hp : 0 < φ p := by
    rw [he]
    have hc : Continuous fun k ↦ ‖p k‖ ^ 2 * (a k).re := by fun_prop
    apply integral_pos_of_integrable_nonneg_ne_zero (x := 1) hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    · intro k
      rcases le_total (a k).re 0 with hk|hk
      · simp [p,max_eq_left hk]
      exact mul_nonneg (sq_nonneg _) hk
    have hp' : p 1 ≠ 0 := by simpa [p,max_eq_right h.le] using h.ne'
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hp')) h.ne'
  have hc : Continuous φ :=
    ((continuous_pair (dk := dk) ha).comp (show Continuous sq from
      continuous_id.mul continuous_star)).re
  obtain ⟨f,hf,hf'⟩ := mem_closure_iff_nhds.mp (dense_compact K p) _
    ((hc.tendsto p).eventually (lt_mem_nhds hp))
  refine ⟨fun k ↦ ‖f k‖^2,by fun_prop,fun _ ↦ sq_nonneg _,?_,(he f) ▸ hf⟩
  have hfk : FiniteKernel (fun k ↦ f k * conj (f k)) :=
    OpenCell.Kernels.mul hf' (conjugate hf')
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq] using hfk

variable {X G : Type*} [Group G] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] {t : G →* X →L[ℂ] X} {i : K →* G}

def CompactFunctional (i : K →* G) (t : G →* X →L[ℂ] X) (L : X →L[ℂ] ℂ) :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k ↦ fun x ↦ L (t (i k) x)))

variable [ContinuousSMul ℂ X] [BaireSpace X] [FirstCountableTopology X]
  [dk.IsMulRightInvariant]

omit [dk.IsOpenPosMeasure] [T2Space K] in
theorem finite_functional (ht : ∀ x, Continuous fun k ↦ t (i k) x)
    (L : X →L[ℂ] ℂ) {κ : K → ℂ} (hk : Continuous κ) (hf : FiniteKernel κ) :
    ∃ T : X →L[ℂ] ℂ, CompactFunctional i t T ∧
      ∀ x, T x = ∫ k, κ k * L (t (i k) x) ∂dk := by
  let U : X →ₗ[ℂ] C(K,ℂ) :=
    ⟨⟨fun x ↦ ⟨_,L.continuous.comp (ht x)⟩,fun x y ↦ ContinuousMap.ext fun k ↦
      by simp only [ContinuousMap.coe_mk,Function.comp_apply,add_apply,map_add]⟩,
      fun c x ↦ ContinuousMap.ext fun k ↦ by
        simp only [ContinuousMap.coe_mk,Function.comp_apply,smul_apply,map_smul,
          RingHom.id_apply]⟩
  have hu : Continuous U := by
    apply continuous_of_graph
    intro x y z hx hy
    exact ContinuousMap.ext fun k ↦ tendsto_nhds_unique
      ((L.comp (t (i k))).continuous.continuousAt.tendsto.comp hx)
      ((continuous_eval_const k).continuousAt.tendsto.comp hy)
  let T : X →L[ℂ] ℂ := {
    toFun x := ∫ k, κ k * L (t (i k) x) ∂dk
    map_add' x y := by
      simp only [map_add,mul_add]
      exact integral_add
        ((hk.mul (L.continuous.comp (ht x))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hk.mul (L.continuous.comp (ht y))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    map_smul' c x := by simp only [map_smul,smul_eq_mul,RingHom.id_apply,mul_left_comm (κ _),
      integral_const_mul]
    cont := by
      simp_rw [mul_comm (κ _)]
      exact (continuous_pair hk).comp hu }
  let S := OpenCell.Kernels.span κ
  have : FiniteDimensional ℂ S := hf
  have hint (f : S) (x : X) : Integrable (fun k ↦ f.val k * L (t (i k) x)) dk := by
    have hfc : Continuous f.val := by
      obtain ⟨f,hf⟩ := f
      induction hf using Submodule.span_induction with
      | mem f h => obtain ⟨a,rfl⟩ := h; exact hk.comp (continuous_id.mul continuous_const)
      | zero => exact continuous_const
      | add _ _ _ _ ha hb => exact ha.add hb
      | smul _ _ _ ha => exact continuous_const.smul ha
    exact (hfc.mul (L.continuous.comp (ht x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let op : S →ₗ[ℂ] X → ℂ := {
    toFun f x := ∫ k, f.val k * L (t (i k) x) ∂dk
    map_add' f g := funext fun x ↦ by
      simp only [Submodule.coe_add,Pi.add_apply,add_mul,integral_add (hint f x) (hint g x)]
    map_smul' c f := funext fun x ↦ by
      simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        mul_assoc,integral_const_mul] }
  refine ⟨T,Submodule.finiteDimensional_of_le (S₂ := op.range)
    (Submodule.span_le.mpr ?_),fun _ ↦ rfl⟩
  rintro _ ⟨k,rfl⟩
  refine ⟨⟨_,translate κ k⁻¹⟩,funext fun x ↦ ?_⟩
  change (∫ l, κ (l*k⁻¹) * L (t (i l) x) ∂dk) =
    ∫ l, κ l * L (t (i l) (t (i k) x)) ∂dk
  rw [← integral_mul_right_eq_self (fun l ↦ κ (l*k⁻¹) * L (t (i l) x)) k]
  simp only [mul_inv_cancel_right,map_mul]
  rfl

end BMSZ.Analysis.StarExact.Decay
