import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import CombUnipotent.Unitary.UFOutputImaginary
import CombUnipotent.Unitary.UFOutputScalar
import CombUnipotent.Unitary.UFIndexFamily

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Normalization transfers every real approximate eigenvalue to the same domain sequence. -/
theorem frequency_output_family (b : ℕ → W → ℝ) (D : ι → W →ₗ[ℂ] W) (h : ℕ → ℝ) (x : ℕ → W) (z : ι → ℕ → W) (v : ℕ → W) (s : ℝ) (t : ι → ℝ) (hs : 0 < s) (hv : ∀ n, ‖v n‖ = 1) (hx : Tendsto (fun n => x n - s • v n) atTop (𝓝 0)) (hz : ∀ i, Tendsto (fun n => z i n - t i • v n) atTop (𝓝 0)) (hd : ∀ i, Tendsto (fun n => (h n : ℂ) • D i (x n) - Complex.I • z i n) atTop (𝓝 0)) (hsb : ∀ n (r : ℝ) (w : W), b n (r • w) = |r| * b n w) (hp : ∀ n w, 0 ≤ b n w) (K : ℝ) (hv0 : Tendsto (fun n => b n (v n)) atTop (𝓝 0)) (hK : ∀ᶠ n in atTop, b n (x n) ≤ K * b n (v n)) : (∀ᶠ n in atTop, ‖(‖x n‖⁻¹ • x n)‖ = 1) ∧ Tendsto (fun n => b n (‖x n‖⁻¹ • x n)) atTop (𝓝 0) ∧ ∀ i, Tendsto (fun n => (h n : ℂ) • D i (‖x n‖⁻¹ • x n) - (Complex.I * ((t i / s : ℝ) : ℂ)) • (‖x n‖⁻¹ • x n)) atTop (𝓝 0) := by
  letI : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
  obtain ⟨I, hI⟩ := frequency_output_imaginary W
  let B : ι → ℕ → W →ₗ[ℝ] W :=
    fun i n => ((h n : ℂ) • D i).restrictScalars ℝ
  have hD : ∀ i ∈ (Finset.univ : Finset ι),
      Tendsto (fun n => B i n (x n) - I (z i n)) atTop (𝓝 0) := by
    intro i _
    have hdi := hd i
    simp only [← hI] at hdi
    exact hdi
  have H := rayleigh_sequence_family b B I x z v s t hs hv hx
    (Finset.univ : Finset ι) (fun i _ => hz i) hD hsb hp K hv0 hK
  refine ⟨H.1, H.2.1, ?_⟩
  intro i
  have hi := H.2.2 i (Finset.mem_univ i)
  simp only [hI, frequency_output_scalar] at hi
  exact hi

end BMSZ.Theory.Paper.JAMS
