import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFCompactPathBound
import CombUnipotent.Unitary.UFAverageComm
import CombUnipotent.Unitary.UFAverageExpectation
import CombUnipotent.Unitary.UFAverageDecay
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

/-- Two differentiated averages and the mixed formula suffice for the uniform projection estimate. -/
theorem frequency_average_bound (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (T : S.G →* (W ≃ₗᵢ[ℂ] W)) (J : W →ₗᵢ[ℂ] V) (hj : ∀ g x, J (T g x) = U g (J x)) (D : ι → W →ₗ[ℂ] W) (ht : ∀ g j x, D j (T g x) = T g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • D i x)) (hsk : ∀ i x y, ⟪x, D i y⟫_ℂ = -⟪D i x, y⟫_ℂ) (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : ∀ j n, N ≤ n → ∀ y, ‖A j n y‖ ≤ M * ‖y‖) (hB : ∀ j n, N ≤ n → ∀ y, compactTestNorm U P H α (J (A j n y)) ≤ K * compactTestNorm U P H α (J y)) (hsym : ∀ j n, N ≤ n → ∀ x y, ⟪A j n x,y⟫_ℂ = ⟪x,A j n y⟫_ℂ) (hquarter : ∀ n, N ≤ n → ∀ y, ‖y‖ = 1 → ((2 : ℝ)^n)⁻¹ * ‖fun i => D i y‖ ≤ 2 → ‖A none n y - y‖ ≤ 1 / 4) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hd : ∀ i n, N ≤ n → ∀ y, ‖(((2 : ℝ)^n)⁻¹ : ℂ) • D i (A none n y) - Complex.I • A (some i) n y‖ ≤ r n * ‖y‖) (hrn : ∀ n, N ≤ n → 0 ≤ r n) (hR : ∀ i n, N ≤ n → ∀ y, ‖A none n ((((2 : ℝ)^n)⁻¹ : ℂ) • D i y) - Complex.I • A (some i) n y‖ ≤ r n * ‖y‖) (Q : ι → ι → ℕ → W → W) (hmix : ∀ j k n, N ≤ n → ∀ y, ‖(((2 : ℝ)^n)⁻¹ : ℂ) • D j (A (some k) n y) - Q j k n y‖ ≤ r n * ‖y‖) (hswap : ∀ j k n, N ≤ n → ∀ y, Q j k n y = Q k j n y) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ L : ℝ, ∀ n, N ≤ n → ∀ y, ‖frequencyWord (fun i => (((2 : ℝ)^n)⁻¹ : ℂ) • D i) w (A none n y)‖ ≤ L * ‖y‖) (hid : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → ∃ b : ℂ, ∀ y : W, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map (fun i : ι => LinearMap.toMatrix e e (dualAxis S.sig a i).val)).prod)) • frequencyWord D (List.ofFn (t.1 ∘ t.2)) y) = b • y) (hp : P ≠ 0) (hirr : ∀ L : Submodule ℂ V, IsClosed (L : Set V) → (∀ g : S.G, ∀ v : V, v ∈ L → U g v ∈ L) → L = ⊥ ∨ L = ⊤) [CompactSpace K₀] (ιK : K₀ →* S.G) (hk : ∀ k, H (ιK k) = 1) (ρ : K₀ →* Module.End ℂ V) (hρ : ∀ k w, ρ k w = U (ιK k) w) (hrf : FiniteTypes ρ) [Nonempty I] (B : K₀ →* (E ≃ₗᵢ[ℂ] E)) (d : OrthonormalBasis I ℂ E) (hB₀ : Function.Injective B) (hct : ∀ i, Continuous (fun k : K₀ => B k (d i))) (B₀ : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ → S.G) (hf : ∀ z ∈ B₀, F z 0 = 1) (hpath : ∀ z ∈ B₀, ∀ x : W, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => U (F z s) (J x)) (U (F z t) (J (∑ j, z j • D j x))) t) (hcov : ∀ ε : ℝ, 0 < ε → ∃ O : Set K₀, IsOpen O ∧ 1 ∈ O ∧ ∀ k ∈ O, ∃ z ∈ B₀, (∑ j, |z j|) ≤ ε ∧ F z 1 = ιK k) : polynomialTest (fun x => compactTestNorm U P H α (J x)) (fun x => ‖fun i => D i x‖) := by
  refine frequency_path_bound S a e U P H α hH ha hc hm T J hj D ht hsk A N M K hM hK hA hB (fun n => 4 * M * r n) (frequency_average_decay M r hr) ?_ hsym (3 / 4) ?_ ?_ r hr hd hb hid hp hirr ιK hk ρ hρ hrf B d hB₀ hct B₀ F hf hpath hcov
  · intro j k n hn y
    exact frequency_average_comm (fun i => A i n) (fun i => (((2 : ℝ)^n)⁻¹ : ℂ) • D i) (fun i l => Q i l n) M (r n) hM (hrn n hn) (fun i => hA i n hn) (fun i => hR i n hn) (fun i => hd i n hn) (fun i l => hmix i l n hn) (fun i l => hswap i l n hn) j k y
  · norm_num
  · intro n hn y hy h
    exact frequency_average_expectation y (A none n y) hy (hquarter n hn y hy h)

end BMSZ.Theory.Paper.JAMS
