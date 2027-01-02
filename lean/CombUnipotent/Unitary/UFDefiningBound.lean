import CombUnipotent.Unitary.UFDefiningMatrix
import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import CombUnipotent.Unitary.UFHSModel
import CombUnipotent.Unitary.UFHSContinuous
import CombUnipotent.Unitary.UFHSRight
import CombUnipotent.Unitary.UFHSInverse
import CombUnipotent.Unitary.UFHSLower
import CombUnipotent.Unitary.UFHSMul
import CombUnipotent.Unitary.UFHSValue
import CombUnipotent.Unitary.UFHeightOn
import CombUnipotent.Unitary.UFHeightOne
import CombUnipotent.Unitary.UFHeightProduct
import CombUnipotent.Unitary.UFHeightSandwich
import CombUnipotent.Unitary.UFHeightTransfer
import CombUnipotent.Unitary.UFDefiningOriginal
import CombUnipotent.Unitary.UFDefiningEndpoints
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFWordModel
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open Set BMSZ.Analysis.SectionTen.HarishChandra
variable {G K₀ E I : Type} [Group G] [Group K₀] [TopologicalSpace K₀]
  [IsTopologicalGroup K₀] [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]

/-- A compact set of endpoints suffices for the defining matrix height of the original projection test. -/
theorem frequency_defining_bound (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (M₀ : S.G →* Matrix I I ℂ) (hcont : Continuous M₀) (α : ℝ) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (T : S.G →* (W ≃ₗᵢ[ℂ] W)) (J : W →ₗᵢ[ℂ] V) (hj : ∀ g x, J (T g x) = U g (J x)) (D : ι → W →ₗ[ℂ] W) (ht : ∀ g j x, D j (T g x) = T g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • D i x)) (hsk : ∀ i x y, ⟪x, D i y⟫_ℂ = -⟪D i x, y⟫_ℂ) (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (M : ℝ) (hM : 0 ≤ M) (μ : Measure Ω) (f : Option ι → Ω → ℂ) (q : ℕ → Ω → ℝ → S.G) (a₀ : ℕ → Ω → ι → ℝ) (hi : ∀ j, Integrable (f j) μ) (hL : ∀ j, (∫ t, ‖f j t‖ ∂μ) ≤ M) (D₀ : Set S.G) (hcompact : IsCompact D₀) (he : ∀ j n, N ≤ n → ∀ t, f j t ≠ 0 → q n t 1 ∈ D₀) (hI : ∀ j n, N ≤ n → ∀ y, Integrable (fun t => f j t • U (q n t 1) (J y)) μ) (hval : ∀ j n, N ≤ n → ∀ y, J (A j n y) = ∫ t, f j t • U (q n t 1) (J y) ∂μ) (h1 : (∫ t, f none t ∂μ) = 1) (hsmall : (∫ t, ‖f none t‖ ∂μ) ≤ 1) (hq : ∀ n, N ≤ n → ∀ t, f none t ≠ 0 → q n t 0 = 1) (hz : ∀ n, N ≤ n → ∀ t, f none t ≠ 0 → (∑ i, |a₀ n t i|) ≤ ((2 : ℝ)^n)⁻¹ / 8) (hder : ∀ n, N ≤ n → ∀ y, ∀ t, f none t ≠ 0 → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun r => U (q n t r) (J y)) (U (q n t s) (J (∑ j, a₀ n t j • D j y))) s) (hsym : ∀ j n, N ≤ n → ∀ x y, ⟪A j n x,y⟫_ℂ = ⟪x,A j n y⟫_ℂ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hd : ∀ i n, N ≤ n → ∀ y, ‖(((2 : ℝ)^n)⁻¹ : ℂ) • D i (A none n y) - Complex.I • A (some i) n y‖ ≤ r n * ‖y‖) (hrn : ∀ n, N ≤ n → 0 ≤ r n) (hR : ∀ i n, N ≤ n → ∀ y, ‖A none n ((((2 : ℝ)^n)⁻¹ : ℂ) • D i y) - Complex.I • A (some i) n y‖ ≤ r n * ‖y‖) (Q : ι → ι → ℕ → W → W) (hmix : ∀ j k n, N ≤ n → ∀ y, ‖(((2 : ℝ)^n)⁻¹ : ℂ) • D j (A (some k) n y) - Q j k n y‖ ≤ r n * ‖y‖) (hswap : ∀ j k n, N ≤ n → ∀ y, Q j k n y = Q k j n y) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ L : ℝ, ∀ n, N ≤ n → ∀ y, ‖frequencyWord (fun i => (((2 : ℝ)^n)⁻¹ : ℂ) • D i) w (A none n y)‖ ≤ L * ‖y‖) (hid : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → ∃ b : ℂ, ∀ y : W, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map (fun i : ι => LinearMap.toMatrix e e (dualAxis S.sig a i).val)).prod)) • frequencyWord D (List.ofFn (t.1 ∘ t.2)) y) = b • y) (hp : P ≠ 0) (hirr : ∀ L : Submodule ℂ V, IsClosed (L : Set V) → (∀ g : S.G, ∀ v : V, v ∈ L → U g v ∈ L) → L = ⊥ ∨ L = ⊤) [CompactSpace K₀] (ιK : K₀ →* S.G) (hK : ∀ k, M₀ (ιK k) * star (M₀ (ιK k)) = 1) (ρ : K₀ →* Module.End ℂ V) (hρ : ∀ k w, ρ k w = U (ιK k) w) (hrf : FiniteTypes ρ) [Nonempty I] (B : K₀ →* (E ≃ₗᵢ[ℂ] E)) (d : OrthonormalBasis I ℂ E) (hB₀ : Function.Injective B) (hct : ∀ i, Continuous (fun k : K₀ => B k (d i))) (B₀ : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ → S.G) (hf : ∀ z ∈ B₀, F z 0 = 1) (hpath : ∀ z ∈ B₀, ∀ x : W, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => U (F z s) (J x)) (U (F z t) (J (∑ j, z j • D j x))) t) (hcov : ∀ ε : ℝ, 0 < ε → ∃ O : Set K₀, IsOpen O ∧ 1 ∈ O ∧ ∀ k ∈ O, ∃ z ∈ B₀, (∑ j, |z j|) ≤ ε ∧ F z 1 = ιK k) : polynomialTest (fun x => compactTestNorm U P (definingMatrixHeight M₀) α (J x)) (fun x => ‖fun i => D i x‖) := by
  obtain ⟨C, hC, hw⟩ := frequency_defining_endpoints M₀ hcont α ha f q N D₀ hcompact he
  exact frequency_defining_original S a e U P (definingMatrixHeight M₀) α
    (definingMatrixHeight_one_le M₀) ha hc (definingMatrixHeight_mul_le M₀)
    (definingMatrixHeight_inv M₀) T J hj D ht hsk A N M C hM hC μ f q a₀ hi hL hw
    hI hval h1 hsmall hq hz hder hsym r hr hd hrn hR Q hmix hswap hb hid hp hirr ιK
    (fun g k => frequency_defining_matrix M₀ ιK hK g (ιK k) ⟨k, rfl⟩) ρ hρ hrf B d
    hB₀ hct B₀ F hf hpath hcov

end BMSZ.Theory.Paper.JAMS
