import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFIndexSequence

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Choose units for the complex test operators entirely inside the required tail. -/
theorem frequency_sample_select (b : ℕ → W → ℝ) (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : ∀ j n, N ≤ n → ∀ y, ‖A j n y‖ ≤ M * ‖y‖) (hp : ∀ n y, 0 ≤ b n y) (ha : ∀ n x y, b n (x+y) ≤ b n x + b n y) (hs : ∀ n (s : ℝ) (x : W), b n (s • x) = |s| * b n x) (hB : ∀ j n, N ≤ n → ∀ y, b n (A j n y) ≤ K * b n y) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hcmt : ∀ j k n, N ≤ n → ∀ y, ‖A j n (A k n y) - A k n (A j n y)‖ ≤ δ n * ‖y‖) (hsym : ∀ j n, N ≤ n → ∀ x y, ⟪A j n x,y⟫_ℂ = ⟪x,A j n y⟫_ℂ) (c : ℝ) (w : ℕ → W) (hw : ∀ n, ‖w n‖ = 1) (hw0 : Tendsto (fun n => b n (w n)) atTop (𝓝 0)) (hc0 : ∃ m, ∀ n, m ≤ n → c ≤ (⟪A none n (w n),w n⟫_ℂ).re) : ∃ (q : Option ι → ℝ) (k : ℕ → ℕ) (v : ℕ → W), c ≤ q none ∧ Tendsto k atTop atTop ∧ (∀ n, N ≤ k n) ∧ (∀ n, ‖v n‖ = 1) ∧ Tendsto (fun n => b (k n) (v n)) atTop (𝓝 0) ∧ ∀ j, Tendsto (fun n => A j (k n) (v n) - q j • v n) atTop (𝓝 0) := by
  classical
  letI : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
  obtain ⟨q, hq, k, v, hmono, hk, hv, hv0, hlim⟩ :=
    rayleigh_sequence_positive b (fun j n => (A j n).restrictScalars ℝ) Finset.univ N M K hM hK hp ha hs
      (fun j _ => hA j) (fun j _ => hB j) δ hδ (fun j _ k _ => hcmt j k)
      (fun j _ n hn x y => congrArg Complex.re (hsym j n hn x y)) none (Finset.mem_univ _) c w hw hw0 hc0
  refine ⟨q, fun n => k (n + N), fun n => v (n + N), hq, ?_, ?_, ?_, ?_, ?_⟩
  · exact hk.comp (tendsto_add_atTop_nat N)
  · exact fun n => (Nat.le_add_left N n).trans (hmono.id_le (n + N))
  · exact fun n => hv (n + N)
  · exact hv0.comp (tendsto_add_atTop_nat N)
  · exact fun j => (hlim j (Finset.mem_univ j)).comp (tendsto_add_atTop_nat N)

end BMSZ.Theory.Paper.JAMS
