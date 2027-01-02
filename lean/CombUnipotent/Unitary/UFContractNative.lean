import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.Unitary.UFContractWords
import CombUnipotent.Unitary.UFContractIdentity
import CombUnipotent.Unitary.UFContractExclude
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The actual trace matrices rule out the common scaled witnesses for the full classical cover. -/
theorem frequency_contract_native (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (y : ℕ → S.G → ι → V) (u : ℕ → V) (hu : ∀ n, ‖u n‖ = 1) (ξ : ι → ℝ) (hp : Tendsto (fun n : ℕ => C n * compactTestNorm U P H α (u n)) atTop (𝓝 (0))) (ht : ∀ n g j, y n g j = U g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • y n 1 i)) (htest : ∀ n g (r : ℝ), 0 ≤ r → (∀ j, ‖y n g j‖ ≤ r) → 1 ≤ C n * compactTestNorm U P H α (U g (u n)) + r) (D : ℕ → ι → V →ₗ[ℂ] V) (h : ℕ → ℝ) (hs : ∀ n i x y, ⟪x, D n i y⟫_ℂ = -⟪D n i x, y⟫_ℂ) (hz : Tendsto h atTop (𝓝 0)) (hy : ∀ n i, y n 1 i = ((h n : ℂ) • D n i) (u n)) (he : ∀ i, Tendsto (fun n : ℕ => (fun n : ℕ => fun i => (h n : ℂ) • D n i) n i (u n) - (Complex.I * (ξ i : ℂ)) • u n) atTop (𝓝 (0))) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ C : ℝ, ∀ n, ‖frequencyWord (fun i => (h n : ℂ) • D n i) (w) (u n)‖ ≤ C) (hid : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → ∃ b : ℂ, ∀ n, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map (fun i : ι => LinearMap.toMatrix e e (dualAxis S.sig a i).val)).prod)) • frequencyWord (D n) (List.ofFn (t.1 ∘ t.2)) (u n)) = b • (u n)) : False := by
  exact frequency_contract_exclude S a e U P H α hH ha hc hm C hC y u hu ξ hp
    (frequency_contract_identity S D h u ξ y hy he) ht htest
    (frequency_contract_words S a e D u h ξ hs hu hz he hb hid)

end BMSZ.Theory.Paper.JAMS
