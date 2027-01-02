import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.Unitary.UFContractSmall
import CombUnipotent.Unitary.UFConjugateExclude
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Finite trace vanishings exclude a common frequency for the translated test on the cover. -/
theorem frequency_contract_exclude (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (y : ℕ → S.G → ι → V) (u : ℕ → V) (hu : ∀ n, ‖u n‖ = 1) (ξ : ι → ℝ) (hp : Tendsto (fun n : ℕ => C n * compactTestNorm U P H α (u n)) atTop (𝓝 (0))) (he : ∀ i, Tendsto (fun n : ℕ => y n 1 i - (Complex.I * ((ξ i) : ℂ)) • u n) atTop (𝓝 (0))) (ht : ∀ n g j, y n g j = U g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • y n 1 i)) (htest : ∀ n g (r : ℝ), 0 ≤ r → (∀ j, ‖y n g j‖ ≤ r) → 1 ≤ C n * compactTestNorm U P H α (U g (u n)) + r) (hz : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → Matrix.trace ((∑ i, (ξ i : ℂ) • LinearMap.toMatrix e e (dualAxis S.sig a i).val) ^ r) = 0) : False := by
  exact frequency_conjugate_exclude U P H α hH ha hc hm C hC y u hu ξ
    (fun g : S.G => fun j i : ι =>
      a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i)
    hp he ht htest (frequency_contract_small S a e ξ hz)

end BMSZ.Theory.Paper.JAMS
