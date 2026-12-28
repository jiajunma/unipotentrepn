import CombUnipotent.Theory.WavefrontGermTermwise

/-! # An absolutely convergent expansion for a compact smoothing kernel -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis.OpenCell Analysis.OpenCell.Frechet Analysis.OpenCell.Induction
open MeasureTheory Filter Topology
open scoped Classical

variable {K E Y : Type} [TopologicalSpace K] [CompactSpace K]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (R : Evaluations K E Y) (D : KernelSeries K E Y)
    {W : K → K → E → (E →L[ℂ] ℂ) → ℂ}

def coeff (k h : K) (x : E) (L : E →L[ℂ] ℂ) (i : ℕ) : ℂ :=
  D.a i * D.d i x * (D.b i h * L (R.ev k (D.v i)))

def Expands (W : K → K → E → (E →L[ℂ] ℂ) → ℂ) : Prop :=
  ∀ k h x L, HasSum (coeff R D k h x L) (W k h x L)

theorem coeff_bound (L : E →L[ℂ] ℂ) {x : K → E} (hx : Continuous x) :
    ∃ M : ℝ, ∀ i k h, ‖coeff R D k h (x h) L i‖ ≤ ‖D.a i‖ * M := by
  obtain ⟨p,hp,hd⟩ := D.dual
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hp.comp hx).continuousOn)
  obtain ⟨q,hq,h⟩ := compact_family R.ev R.joint (testNorm_continuous L)
  obtain ⟨B,hB⟩ := D.vectors q hq
  refine ⟨C*B,?_⟩
  intro i k t
  have hv : ‖L (R.ev k (D.v i))‖ ≤ B := (h k _).trans (hB i)
  have hu : ‖D.d i (x t)‖ ≤ C := (hd i _).trans ((le_abs_self _).trans (hC t (Set.mem_univ _)))
  simp only [coeff,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu
    ((mul_le_of_le_one_left (norm_nonneg _) (D.unit i t)).trans hv)
    (by positivity) ((norm_nonneg _).trans hu)) (norm_nonneg _)

variable [MeasurableSpace K] [OpensMeasurableSpace K] (dk : Measure K) [IsFiniteMeasure dk]

theorem integrate_kernel (h : Expands R D W) (L : E →L[ℂ] ℂ)
    {x : K → E} (hx : Continuous x) {z : K → K} (hz : Continuous z) :
    HasSum (fun i ↦ ∫ t, coeff R D (z t) t (x t) L i ∂dk)
      (∫ t, W (z t) t (x t) L ∂dk) := by
  obtain ⟨M,hM⟩ := coeff_bound R D L hx
  refine integrate_series dk (f := fun i t ↦ coeff R D (z t) t (x t) L i) D.weights
    (fun i ↦ ?_) (fun i t ↦ hM i (z t) t) (fun t ↦ h (z t) t (x t) L)
  have he : Continuous (fun t ↦ R.ev (z t) (D.v i)) :=
    R.joint.comp (continuous_const.prodMk hz)
  exact (continuous_const.mul ((D.d i).continuous.comp hx)).mul
    ((D.profile i).mul (L.continuous.comp he))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
