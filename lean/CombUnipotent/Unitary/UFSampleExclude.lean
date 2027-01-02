import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFSampleUnits
import CombUnipotent.Unitary.UFSampleResidual
import CombUnipotent.Unitary.UFSampleWords
import CombUnipotent.Unitary.UFOutputExclude
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The full family of finite test operators rules out the bad sequence on the invariant domain. -/
theorem frequency_sample_exclude (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (T : S.G →* (W ≃ₗᵢ[ℂ] W)) (J : W →ₗᵢ[ℂ] V) (hj : ∀ g x, J (T g x) = U g (J x)) (D : ι → W →ₗ[ℂ] W) (ht : ∀ g j x, D j (T g x) = T g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • D i x)) (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (htest : ∀ n x, ‖x‖ ≤ C n * compactTestNorm U P H α (J x) + h n * ‖fun i => D i x‖) (hsk : ∀ i x y, ⟪x, D i y⟫_ℂ = -⟪D i x, y⟫_ℂ) (hh0 : Tendsto h atTop (𝓝 0)) (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : ∀ j n, N ≤ n → ∀ y, ‖A j n y‖ ≤ M * ‖y‖) (hB : ∀ j n, N ≤ n → ∀ y, C n * compactTestNorm U P H α (J (A j n y)) ≤ K * (C n * compactTestNorm U P H α (J y))) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hcmt : ∀ j k n, N ≤ n → ∀ y, ‖A j n (A k n y) - A k n (A j n y)‖ ≤ δ n * ‖y‖) (hsym : ∀ j n, N ≤ n → ∀ x y, ⟪A j n x,y⟫_ℂ = ⟪x,A j n y⟫_ℂ) (c : ℝ) (w : ℕ → W) (hw : ∀ n, ‖w n‖ = 1) (hw0 : Tendsto (fun n => C n * compactTestNorm U P H α (J (w n))) atTop (𝓝 0)) (hc0 : ∃ m, ∀ n, m ≤ n → c ≤ (⟪A none n (w n),w n⟫_ℂ).re) (hcpos : 0 < c) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hd : ∀ i n, N ≤ n → ∀ y, ‖(h n : ℂ) • D i (A none n y) - Complex.I • A (some i) n y‖ ≤ r n * ‖y‖) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ L : ℝ, ∀ n, N ≤ n → ∀ y, ‖frequencyWord (fun i => (h n : ℂ) • D i) w (A none n y)‖ ≤ L * ‖y‖) (hid : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → ∃ b : ℂ, ∀ y : W, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map (fun i : ι => LinearMap.toMatrix e e (dualAxis S.sig a i).val)).prod)) • frequencyWord D (List.ofFn (t.1 ∘ t.2)) y) = b • y) : False := by
  obtain ⟨q, k, v, hq, hk, hN, hv, hv0, hlim⟩ :=
    frequency_sample_units S U P H α hH ha hc J C hC A N M K hM hK hA hB δ hδ
      hcmt hsym c w hw hw0 hc0
  exact frequency_output_exclude S a e U P H α hH ha hc hm
    (fun n => C (k n)) (fun n => hC (k n)) T J hj D ht
    (fun n => h (k n)) (fun n => hh (k n))
    (fun n => A none (k n) (v n)) (fun i n => A (some i) (k n) (v n)) v
    (q none) (fun i => q (some i)) (lt_of_lt_of_le hcpos hq) hv (hlim none)
    (fun i => hlim (some i))
    (frequency_sample_residual A N D h r hr hd k hk hN v hv)
    (fun n => htest (k n)) K hv0
    (Filter.Eventually.of_forall (fun n => hB none (k n) (hN n) (v n)))
    hsk (hh0.comp hk) (frequency_sample_words (κ := κ) A N D h hb k hN v hv) hid

end BMSZ.Theory.Paper.JAMS
