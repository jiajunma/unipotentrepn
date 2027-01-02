import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Group.Constructions
import CombUnipotent.Unitary.UFContractExclude
import CombUnipotent.Unitary.UFContractWords
import CombUnipotent.Unitary.UFDomainTranslate
import CombUnipotent.Unitary.UFDomainResidual
import CombUnipotent.Unitary.UFDomainTest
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

/-- The scalar equations on a common invariant domain exclude the scaled alternative for the full covering group. -/
theorem frequency_domain_exclude (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (T : S.G →* (W ≃ₗᵢ[ℂ] W)) (J : W →ₗᵢ[ℂ] V) (hj : ∀ g x, J (T g x) = U g (J x)) (D : ι → W →ₗ[ℂ] W) (ht : ∀ g j x, D j (T g x) = T g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • D i x)) (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (u : ℕ → W) (hu : ∀ n, ‖u n‖ = 1) (ξ : ι → ℝ) (htest : ∀ n x, ‖x‖ ≤ C n * compactTestNorm U P H α (J x) + h n * ‖fun i => D i x‖) (hp : Tendsto (fun n : ℕ => C n * compactTestNorm U P H α (J (u n))) atTop (𝓝 (0))) (he : ∀ i, Tendsto (fun n : ℕ => (h n : ℂ) • D i (u n) - (Complex.I * (ξ i : ℂ)) • u n) atTop (𝓝 (0))) (hs : ∀ i x y, ⟪x, D i y⟫_ℂ = -⟪D i x, y⟫_ℂ) (hz : Tendsto h atTop (𝓝 0)) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ C : ℝ, ∀ n, ‖frequencyWord (fun i => (h n : ℂ) • D i) (w) (u n)‖ ≤ C) (hid : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ → ∃ b : ℂ, ∀ n, (∑ t : (Fin r → ι) × Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ * Matrix.trace ((((List.ofFn t.1)).map (fun i : ι => LinearMap.toMatrix e e (dualAxis S.sig a i).val)).prod)) • frequencyWord D (List.ofFn (t.1 ∘ t.2)) (u n)) = b • (u n)) : False := by
  have htr :
      ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ →
        Matrix.trace ((∑ i, (ξ i : ℂ) •
          LinearMap.toMatrix e e (dualAxis S.sig a i).val) ^ r) = 0 := by
    exact frequency_contract_words (V := W) S a e (fun _ => D) u h ξ
      (fun _ => hs) hu hz he hb hid
  refine frequency_contract_exclude S a e U P H α hH ha hc hm C hC
    (fun n g i => J ((h n : ℂ) • D i (T g (u n)))) (fun n => J (u n))
    (fun n => (J.norm_map (u n)).trans (hu n)) ξ hp
    (frequency_domain_residual S T J D h u ξ he) ?_ ?_ htr
  · intro n g j
    have h1 : T 1 (u n) = u n := by
      calc
        T 1 (u n) = (1 : W ≃ₗᵢ[ℂ] W) (u n) :=
          congrArg (fun L : W ≃ₗᵢ[ℂ] W => L (u n)) (map_one T)
        _ = u n := rfl
    rw [h1]
    exact frequency_domain_translate S a U T J hj D ht (u n) (h n : ℂ) g j
  · exact frequency_domain_test S U P H α T J hj D C h hh u hu htest

end BMSZ.Theory.Paper.JAMS
