import CombUnipotent.Analysis.OpenCellGeometryKernelWindow

/-! # Weak Schwartz functions in complete complex locally convex spaces -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology Real
open scoped NNReal SchwartzMap

open FourierTransform Frechet
open scoped InnerProductSpace ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]


theorem inverse_integrable :
    Integrable (fun x : V ↦ (wt x ^ (volume : Measure V).integrablePower)⁻¹) volume := by
  have h := Measure.integrable_pow_neg_integrablePower (volume : Measure V)
  have he (x : V) : (1 + ‖x‖) ^ (-((volume : Measure V).integrablePower : ℝ)) =
      (wt x ^ (volume : Measure V).integrablePower)⁻¹ := by
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
    rfl
  simp_rw [he] at h
  exact h

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E]
  [FirstCountableTopology E]

structure Rapid (u : V → E) : Prop where
  continuous : Continuous u
  test : ∀ L : E →L[ℂ] ℂ, ∃ f : 𝓢(V,ℂ), ∀ x, L (u x) = f x

namespace Rapid
variable {u : V → E}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [PolynormableSpace ℂ E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
  [FirstCountableTopology E] in
theorem of_supported (hc : Continuous u) (hs : HasCompactSupport u)
    (hd : ∀ L : E →L[ℂ] ℂ, ContDiff ℝ ∞ (L ∘ u)) : Rapid u :=
  ⟨hc,fun L ↦ ⟨(hs.comp_left (map_zero L)).toSchwartzMap (hd L),fun _ ↦ rfl⟩⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E] [FirstCountableTopology E] in
theorem decay (h : Rapid u) (p : Seminorm ℂ E) (hp : Continuous p) (k : ℕ) :
    ∃ C : ℝ, ∀ x, wt x ^ k * p (u x) ≤ C := by
  apply rapid_of_weak _ _ (fun x ↦ pow_pos (wt_pos _) _) _ p hp
  intro L
  obtain ⟨f,hf⟩ := h.test L
  obtain ⟨q,_,hq⟩ := Induction.weight (Z := V) k
  refine ⟨q f,fun x ↦ ?_⟩
  rw [hf,mul_comm]
  exact hq f x

omit [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E] [FirstCountableTopology E] in
theorem weighted (h : Rapid u) (p : Seminorm ℂ E) (hp : Continuous p) (m : ℕ) :
    Integrable (fun x ↦ wt x ^ m * p (u x)) volume := by
  let k := (volume : Measure V).integrablePower
  obtain ⟨C,hC⟩ := h.decay p hp (k+m)
  have hw : Continuous (wt (V := V)) := continuous_const.add continuous_norm
  apply ((inverse_integrable (V := V)).const_mul C).mono'
    (((hw.pow m).mul (hp.comp h.continuous)).aestronglyMeasurable)
  filter_upwards with x
  change ‖wt x ^ m * p (u x)‖ ≤ C * (wt x ^ k)⁻¹
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (wt_pos x).le _) (apply_nonneg _ _)),
    ← div_eq_mul_inv,le_div_iff₀ (pow_pos (wt_pos x) _),mul_comm _ (wt x ^ _),
    ← mul_assoc,← pow_add]
  exact hC x

end Rapid
end BMSZ.Analysis.OpenCell.Kernel
