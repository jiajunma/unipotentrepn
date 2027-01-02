import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFPolynomialIndex
import CombUnipotent.Unitary.UFSampleExclude
import CombUnipotent.Unitary.UFDyadicLimit
import CombUnipotent.Unitary.UFPolynomialControl
import CombUnipotent.Unitary.UFPolynomialLimit
import CombUnipotent.Unitary.UFPolynomialPositive
import CombUnipotent.Unitary.UFPolynomialWords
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

/-- The bad branch at cofinal dyadic scales contradicts the operator and scalar identities. -/
theorem frequency_polynomial_exclude (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (T : S.G →* (W ≃ₗᵢ[ℂ] W)) (J : W →ₗᵢ[ℂ] V) (hj : ∀ g x, J (T g x) = U g (J x)) (D : ι → W →ₗ[ℂ] W) (ht : ∀ g j x, D j (T g x) = T g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • D i x)) (hsk : ∀ i x y, ⟪x, D i y⟫_ℂ = -⟪D i x, y⟫_ℂ) (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : ∀ j n, N ≤ n → ∀ y, ‖A j n y‖ ≤ M * ‖y‖) (hB : ∀ j n, N ≤ n → ∀ y, compactTestNorm U P H α (J (A j n y)) ≤ K * compactTestNorm U P H α (J y)) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hcmt : ∀ j k n, N ≤ n → ∀ y, ‖A j n (A k n y) - A k n (A j n y)‖ ≤ δ n * ‖y‖) (hsym : ∀ j n, N ≤ n → ∀ x y, ⟪A j n x,y⟫_ℂ = ⟪x,A j n y⟫_ℂ) (c : ℝ) (hcpos : 0 < c) (hc0 : ∀ n, N ≤ n → ∀ y, ‖y‖ = 1 → ((2 : ℝ)^n)⁻¹ * ‖fun i => D i y‖ ≤ 2 → c ≤ (⟪A none n y,y⟫_ℂ).re) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hd : ∀ i n, N ≤ n → ∀ y, ‖(((2 : ℝ)^n)⁻¹ : ℂ) • D i (A none n y) - Complex.I • A (some i) n y‖ ≤ r n * ‖y‖) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ L : ℝ, ∀ n, N ≤ n → ∀ y, ‖frequencyWord (fun i => (((2 : ℝ)^n)⁻¹ : ℂ) • D i) w (A none n y)‖ ≤ L * ‖y‖) (hid : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → ∃ b : ℂ, ∀ y : W, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map (fun i : ι => LinearMap.toMatrix e e (dualAxis S.sig a i).val)).prod)) • frequencyWord D (List.ofFn (t.1 ∘ t.2)) y) = b • y) (n : ℕ → ℕ) (hn : ∀ i, i ≤ n i) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (w : ℕ → W) (hw : ∀ i, ‖w i‖ = 1) (hdw : ∀ i, ((2 : ℝ)^(n i))⁻¹ * ‖fun j => D j (w i)‖ ≤ 2) (hw0 : ∀ i, C i * compactTestNorm U P H α (J (w i)) < ((2 : ℝ)^i)⁻¹) (htest : ∀ i x, ‖x‖ ≤ C i * compactTestNorm U P H α (J x) + ((2 : ℝ)^(n i))⁻¹ * ‖fun j => D j x‖) : False := by
  have hn0 := frequency_polynomial_index n hn
  have hpow (m : ℕ) :
      Complex.ofReal (((2 : ℝ) ^ m)⁻¹) = (((2 : ℝ) ^ m)⁻¹ : ℂ) := by
    norm_cast
  exact frequency_sample_exclude S a e U P H α hH ha hc hm C hC T J hj D ht
    (fun i => ((2 : ℝ) ^ n i)⁻¹)
    (fun i => inv_nonneg.mpr (pow_nonneg (by norm_num) _))
    htest hsk (dyadic_mesh_tendsto n hn)
    (fun j i => A j (n i)) N M K hM hK
    (fun j i hi => hA j (n i) (hi.trans (hn i)))
    (frequency_polynomial_control S U P H α J A N K hB n hn C hC)
    (fun i => δ (n i)) (hδ.comp hn0)
    (fun j k i hi => hcmt j k (n i) (hi.trans (hn i)))
    (fun j i hi => hsym j (n i) (hi.trans (hn i)))
    c w hw
    (frequency_polynomial_limit S U P H α hH ha hc J C hC w hw0)
    (frequency_polynomial_positive D A N c hc0 n hn w hw hdw)
    hcpos (fun i => r (n i)) (hr.comp hn0)
    (by
      intro j i hi y
      change ‖Complex.ofReal (((2 : ℝ) ^ n i)⁻¹) • D j (A none (n i) y) -
        Complex.I • A (some j) (n i) y‖ ≤ r (n i) * ‖y‖
      rw [hpow (n i)]
      exact hd j (n i) (hi.trans (hn i)) y)
    (by
      simpa only [hpow] using
        (frequency_polynomial_words (κ := κ) D A N hb n hn))
    hid

end BMSZ.Theory.Paper.JAMS
