import CombUnipotent.Analysis.ThetaCompactTypes
import CombUnipotent.Unitary.UFMeanFinite
import CombUnipotent.Unitary.UFMeanHom
import CombUnipotent.Unitary.UFMeanPreserve
import CombUnipotent.Unitary.UFAppliedCont
import CombUnipotent.Unitary.UFTestTriangle
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- The compact projection criterion for simultaneous weighted translates of the unitary action. -/
theorem compact_mean_unitary (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hM : ∀ g h, H (g*h) ≤ H g * H h) (hS : ∀ g, H g⁻¹ = H g) (i : K →* G) (hK : ∀ k, H (i k) = 1) (r : K →* Module.End ℂ V) (hr : FiniteTypes r) (τ : K →* Module.End ℂ Z) (v : Z) (hR : ∀ k w, r k w = U (i k) w) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (R : ℝ) (B : W → V) (t : K → ℝ) (c : ℝ) (ht : ∀ k, 0 ≤ t k) (hc : 0 < c) (O : Set K) (e : ℝ) (he : 0 ≤ e) (hsmall : 8*e ≤ c) (hoff : ∀ k, k ∉ O → t k ≤ e) (hm : ∀ z, L z ≤ R * ‖z‖ → compactMean t (fun k => U (i k) (j z)) c (B z)) (hu : ∀ z, L z ≤ R * ‖z‖ → ∀ k ∈ O, ‖U (i k) (j z) - j z‖ ≤ ‖j z‖/4) (hF : ∀ z : W, ∃ A : Z →ₗ[ℂ] V, (∀ k u, A (τ k u) = U (i k) (A u)) ∧ c • B z = A v) : compactApproxAt j (compactTestNorm U P H a) L R := by
  refine compact_mean_finite_types (compactTestNorm U P H a)
    (compactTestNorm_continuous U P H a hH ha hP)
    (fun u w => compactTestNorm_add_le U P H a hH ha hP u w)
    (fun b w hb => compact_test_nonnegative_smul U P H a b w hb)
    r hr τ v j L R B (fun z k => U (i k) (j z)) t c ht hc O e he hsmall hoff
    hm ?_ ?_ ?_ ?_
  · intro z hz k
    simp
  · intro z hz k
    exact compact_test_on_compact U P H a hH ha hP hM hS i hK (j z) k
  · exact hu
  · intro z
    rcases hF z with ⟨A, hA, hAB⟩
    refine ⟨A, ?_, hAB⟩
    intro k u
    rw [hR]
    exact hA k u

end BMSZ.Theory.Paper.JAMS
