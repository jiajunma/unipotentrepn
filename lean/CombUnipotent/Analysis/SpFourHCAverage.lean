import CombUnipotent.Analysis.SpFourHCTube
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Reduction of the compact mean to a small invariant tube -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Real MeasureTheory Set
open QFour (E cross cross_cont)
open scoped ENNReal

def mean (t : ℝ) (x : Space) : ℝ := ∫ k : K, kernel t (act k.val⁻¹ x) ∂dk

theorem mean_kernel_cont (t : ℝ) :
    Continuous fun p : Space × K ↦ kernel t (act p.2.val⁻¹ p.1) := by
  have h : Continuous fun p : Space × K ↦ (p.2.val⁻¹,p.1) :=
    ((continuous_subtypeVal.comp continuous_snd).inv).prodMk continuous_fst
  exact (kernel_cont t).comp (act_cont.comp h)

theorem mean_cont (t : ℝ) : Continuous (mean t) := by
  have hc : Continuous (Function.uncurry (fun x : Space ↦ fun k : K ↦
      kernel t (act k.val⁻¹ x))) := mean_kernel_cont t
  simpa only [setIntegral_univ] using!
    continuous_parametric_integral_of_continuous (μ := dk) hc isCompact_univ

theorem mean_integrable (t : ℝ) (x : Space) :
    Integrable (fun k : K ↦ kernel t (act k.val⁻¹ x)) dk := by
  have h := (mean_kernel_cont t).comp ((continuous_const (y := x)).prodMk continuous_id')
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_pos (t : ℝ) (x : Space) : 0 < mean t x := by
  rw [mean,integral_pos_iff_support_of_nonneg (fun _ ↦ (kernel_pos _ _).le) (mean_integrable t x)]
  have he : Function.support (fun k : K ↦ kernel t (act k.val⁻¹ x)) = univ :=
    eq_univ_of_forall (fun _ ↦ (kernel_pos _ _).ne')
  rw [he,measure_univ]
  exact zero_lt_one

theorem mean_compact (t : ℝ) (x : Space) (k : K) :
    mean t (act k.val x) = mean t x := by
  have h (j : K) : act j.val⁻¹ (act k.val x) = act (k⁻¹*j).val⁻¹ x := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,act_mul]
  unfold mean
  simp only [h]
  exact integral_mul_left_eq_self (fun j : K ↦ kernel t (act j.val⁻¹ x)) k⁻¹

theorem mean_zero (t : ℝ) {x : Space} (hx : x ∈ tube 0) : mean t E ≤ mean t x := by
  obtain ⟨c,k,hc,hc',he⟩ := tube_zero hx
  rw [he,← mean_compact t E k]
  apply integral_mono (mean_integrable _ _) (mean_integrable _ _)
  intro j
  dsimp only
  rw [map_smul]
  exact kernel_radial _ _ hc hc' _

theorem mean_lower (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/16 ∧ ∀ x ∈ tube ε, mean t E / 2 ≤ mean t x := by
  let B := tube (1/16) ∩ {x | mean t x ≤ mean t E / 2}
  have hb : IsCompact B := (tube_compact _).inter_right
    (isClosed_le (mean_cont _) continuous_const)
  by_cases he : B.Nonempty
  · obtain ⟨x,hx,h⟩ := hb.exists_isMinOn he (dev_cont.comp cross_cont).continuousOn
    have hp : 0 < dev (cross x) := by
      by_contra! h'
      have h₁ := mean_zero t (x := x) ⟨hx.1.1,h'⟩
      have h₂ : mean t x ≤ mean t E / 2 := hx.2
      linarith [mean_pos t E]
    refine ⟨dev (cross x)/2,by positivity,by linarith [hx.1.2],fun y hy ↦ ?_⟩
    by_contra! hlt
    have hb' : y ∈ B := ⟨⟨hy.1,hy.2.trans (by linarith [hx.1.2])⟩,hlt.le⟩
    have h₀ : dev (cross x) ≤ dev (cross y) := h hb'
    linarith [hy.2]
  · exact ⟨1/16,by norm_num,le_rfl,fun x hx ↦ le_of_not_gt fun h ↦ he ⟨x,hx,h.le⟩⟩

theorem mean_integral (t ε : ℝ) :
    (∫ x in tube ε, mean t x) = ∫ x in tube ε, kernel t x := by
  have : BorelSpace K := inferInstance
  have : SecondCountableTopology K := inferInstance
  have hi := (mean_kernel_cont t).continuousOn.integrableOn_compact
    (μ := volume.prod dk) ((tube_compact ε).prod (isCompact_univ (X := K)))
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hi
  have he (k : K) : (∫ x in tube ε, kernel t (act k.val⁻¹ x)) =
      ∫ x in tube ε, kernel t x :=
    (tube_volume k⁻¹ ε).integral_comp (act k.val⁻¹).toHomeomorph.measurableEmbedding _
  unfold mean
  rw [integral_integral_swap (f := fun x : Space ↦ fun k : K ↦ kernel t (act k.val⁻¹ x)) hi]
  simp only [he,integral_const,probReal_univ,one_smul]

theorem tube_estimate (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/16 ∧ volume (tube ε) * ENNReal.ofReal (mean t E / 2) ≤
      ∫⁻ x in tube ε, ENNReal.ofReal (kernel t x) := by
  obtain ⟨ε,hε,hε',h⟩ := mean_lower t
  have ht := tube_compact ε
  have hi := (kernel_cont t).continuousOn.integrableOn_compact (μ := volume) ht
  refine ⟨ε,hε,hε',?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun x ↦ (kernel_pos t x).le)),← mean_integral]
  have hn : (volume : Measure Space) (tube ε) ≠ ∞ := ht.measure_lt_top.ne
  have he : volume (tube ε) * ENNReal.ofReal (mean t E / 2) =
      ENNReal.ofReal (∫ _ in tube ε, mean t E / 2) := by
    rw [setIntegral_const,smul_eq_mul,ENNReal.ofReal_mul measureReal_nonneg,
      Measure.real,ENNReal.ofReal_toReal hn]
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  exact setIntegral_mono_on (integrableOn_const hn) ((mean_cont _).continuousOn.integrableOn_compact ht)
    ht.measurableSet h

theorem mean_wall {t : ℝ} (ht : 0 ≤ t) :
    xi (Principal.wall t) ≤ 256 * exp (-7*t) * mean t E := by
  rw [xi_eq (show Sorted (Principal.wall t) from ⟨ht,le_rfl⟩),spherical,mean,← integral_const_mul]
  exact integral_mono ((weight_cont.comp (continuous_const.mul continuous_subtypeVal)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((mean_integrable _ _).const_mul _) (wall_upper ht)

end BMSZ.Analysis.Principal.Model.SpFour
