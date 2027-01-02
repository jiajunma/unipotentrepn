import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFAppliedAlternative
import CombUnipotent.Unitary.UFPolynomialScale
import CombUnipotent.Unitary.UFPolynomialExclude
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFWordModel
import CombUnipotent.Unitary.UFDyadicModel
import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The weighted compact projection has one polynomial bound on the whole invariant domain under the dyadic operator estimates. -/
theorem frequency_polynomial_bound (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (T : S.G →* (W ≃ₗᵢ[ℂ] W)) (J : W →ₗᵢ[ℂ] V) (hj : ∀ g x, J (T g x) = U g (J x)) (D : ι → W →ₗ[ℂ] W) (ht : ∀ g j x, D j (T g x) = T g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • D i x)) (hsk : ∀ i x y, ⟪x, D i y⟫_ℂ = -⟪D i x, y⟫_ℂ) (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : ∀ j n, N ≤ n → ∀ y, ‖A j n y‖ ≤ M * ‖y‖) (hB : ∀ j n, N ≤ n → ∀ y, compactTestNorm U P H α (J (A j n y)) ≤ K * compactTestNorm U P H α (J y)) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hcmt : ∀ j k n, N ≤ n → ∀ y, ‖A j n (A k n y) - A k n (A j n y)‖ ≤ δ n * ‖y‖) (hsym : ∀ j n, N ≤ n → ∀ x y, ⟪A j n x,y⟫_ℂ = ⟪x,A j n y⟫_ℂ) (c : ℝ) (hcpos : 0 < c) (hc0 : ∀ n, N ≤ n → ∀ y, ‖y‖ = 1 → ((2 : ℝ)^n)⁻¹ * ‖fun i => D i y‖ ≤ 2 → c ≤ (⟪A none n y,y⟫_ℂ).re) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hd : ∀ i n, N ≤ n → ∀ y, ‖(((2 : ℝ)^n)⁻¹ : ℂ) • D i (A none n y) - Complex.I • A (some i) n y‖ ≤ r n * ‖y‖) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ L : ℝ, ∀ n, N ≤ n → ∀ y, ‖frequencyWord (fun i => (((2 : ℝ)^n)⁻¹ : ℂ) • D i) w (A none n y)‖ ≤ L * ‖y‖) (hid : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → ∃ b : ℂ, ∀ y : W, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map (fun i : ι => LinearMap.toMatrix e e (dualAxis S.sig a i).val)).prod)) • frequencyWord D (List.ofFn (t.1 ∘ t.2)) y) = b • y) (hp : P ≠ 0) (hirr : ∀ L : Submodule ℂ V, IsClosed (L : Set V) → (∀ g : S.G, ∀ v : V, v ∈ L → U g v ∈ L) → L = ⊥ ∨ L = ⊤) (happrox : ∀ R : ℝ, 1 ≤ R → compactApproxAt (⟨J.toLinearMap.restrictScalars ℝ, J.norm_map⟩ : W →ₗᵢ[ℝ] V) (compactTestNorm U P H α) (fun x => ‖fun i => D i x‖) R) : polynomialTest (fun x => compactTestNorm U P H α (J x)) (fun x => ‖fun i => D i x‖) := by
  rcases compactTestNorm_dyadic U P H α hH ha hc hp hirr
    (⟨J.toLinearMap.restrictScalars ℝ, J.norm_map⟩ : W →ₗᵢ[ℝ] V)
    (fun x => ‖fun i => D i x‖) happrox (fun _ => norm_nonneg _)
    (frequency_polynomial_scale D) with h | ⟨b, _, _, n, w, hn, _, hw, hall⟩
  · exact h
  · exact False.elim (frequency_polynomial_exclude S a e U P H α hH ha hc hm T J hj D ht hsk A N M K hM hK hA hB δ hδ hcmt hsym c hcpos hc0 r hr hd hb hid n hn (fun i => (2 : ℝ) ^ (b (n i))) (fun _ => pow_nonneg (by norm_num) _) w (fun i => (hw i).1) (fun i => (hw i).2.1) (fun i => (hw i).2.2) hall)

end BMSZ.Theory.Paper.JAMS
