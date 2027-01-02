import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import CombUnipotent.Unitary.UFOutputFamily
import CombUnipotent.Unitary.UFOutputTail
import CombUnipotent.Unitary.UFOutputBounds
import CombUnipotent.Unitary.UFTestLower
import CombUnipotent.Unitary.UFDomainExclude
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFWordModel
import CombUnipotent.Unitary.UFOutputTest

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- One common first output contradicts the domain test under the scalar equations on the invariant space. -/
theorem frequency_output_exclude (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (T : S.G →* (W ≃ₗᵢ[ℂ] W)) (J : W →ₗᵢ[ℂ] V) (hj : ∀ g x, J (T g x) = U g (J x)) (D : ι → W →ₗ[ℂ] W) (ht : ∀ g j x, D j (T g x) = T g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • D i x)) (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (x : ℕ → W) (z : ι → ℕ → W) (v : ℕ → W) (s : ℝ) (t : ι → ℝ) (hs : 0 < s) (hv : ∀ n, ‖v n‖ = 1) (hx : Tendsto (fun n => x n - s • v n) atTop (𝓝 0)) (hz : ∀ i, Tendsto (fun n => z i n - t i • v n) atTop (𝓝 0)) (hd : ∀ i, Tendsto (fun n => (h n : ℂ) • D i (x n) - Complex.I • z i n) atTop (𝓝 0)) (htest : ∀ n x, ‖x‖ ≤ C n * compactTestNorm U P H α (J x) + h n * ‖fun i => D i x‖) (K : ℝ) (hv0 : Tendsto (fun n => C n * compactTestNorm U P H α (J (v n))) atTop (𝓝 0)) (hK : ∀ᶠ n in atTop, C n * compactTestNorm U P H α (J (x n)) ≤ K * (C n * compactTestNorm U P H α (J (v n)))) (hsk : ∀ i x y, ⟪x, D i y⟫_ℂ = -⟪D i x, y⟫_ℂ) (hh0 : Tendsto h atTop (𝓝 0)) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ C : ℝ, ∀ n, ‖frequencyWord (fun i => (h n : ℂ) • D i) w (x n)‖ ≤ C) (hid : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → ∃ b : ℂ, ∀ y : W, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map (fun i : ι => LinearMap.toMatrix e e (dualAxis S.sig a i).val)).prod)) • frequencyWord D (List.ofFn (t.1 ∘ t.2)) y) = b • y) : False := by
  letI : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
  obtain ⟨hu, hu0, hlim⟩ := frequency_output_family
    (fun n w => C n * compactTestNorm U P H α (J w)) D h x z v s t hs hv hx hz hd
    (frequency_output_test S U P H α J C)
    (fun n w => mul_nonneg (hC n)
      (compactTestNorm_nonneg U P H α hH ha hc (J w))) K hv0 hK
  obtain ⟨N, hN⟩ := frequency_output_tail x v s hs hv hx hu
  refine frequency_domain_exclude S a e U P H α hH ha hc hm
    (fun n => C (n + N)) (fun n => hC (n + N)) T J hj D ht
    (fun n => h (n + N)) (fun n => hh (n + N))
    (fun n => ‖x (n + N)‖⁻¹ • x (n + N)) (fun n => (hN n).1)
    (fun i => t i / s) (fun n => htest (n + N)) ?_ ?_ hsk ?_ ?_ ?_
  · exact hu0.comp (tendsto_add_atTop_nat N)
  · intro i
    exact (hlim i).comp (tendsto_add_atTop_nat N)
  · exact hh0.comp (tendsto_add_atTop_nat N)
  · exact frequency_output_bounds (κ := κ) D h x s N (fun n => (hN n).2) hb
  · intro r hr hrc
    obtain ⟨b, hbid⟩ := hid r hr hrc
    exact ⟨b, fun n => hbid (‖x (n + N)‖⁻¹ • x (n + N))⟩

end BMSZ.Theory.Paper.JAMS
