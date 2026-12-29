import CombUnipotent.Howe.TraceJets

/-!
# Scalar coefficients of rescaled windows

The estimate is uniform in the vector of unit seminorm and in
the choice of dominated functional. It passes to pointwise limits.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis MeasureTheory Filter Topology
open scoped Classical SchwartzMap

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} {c : Coordinates G B n}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} (hs : ∀ x, Continuous fun g ↦ π g x)

def windowCoefficient (a : Window c) (r : ℝ) (v : E) (L : E →L[ℂ] ℂ) :
    𝓢(Box n, ℂ) →ₗ[ℂ] ℂ where
  toFun φ := L (a.smear hs r φ v)
  map_add' φ ψ := by
    rw [(a.applied hs r (φ+ψ) v L).2,(a.applied hs r φ v L).2,(a.applied hs r ψ v L).2,
      ← integral_add (a.applied hs r φ v L).1 (a.applied hs r ψ v L).1]
    simp only [Window.density,add_apply,mul_add,add_mul]
  map_smul' t φ := by
    rw [(a.applied hs r (t • φ) v L).2,(a.applied hs r φ v L).2,
      RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    simp only [Window.density,smul_apply,smul_eq_mul]
    ring

variable {κ : Type*} {l : Filter κ} [l.NeBot] {r : κ → ℝ}
  {v : κ → E} {L : κ → E →L[ℂ] ℂ} {M : 𝓢(Box n, ℂ) → ℂ}
  (hu : ∀ φ, Tendsto (fun i ↦ L i ((Window.unit c).smear hs (r i) φ (v i))) l (𝓝 (M φ)))

def limitFunctional : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ where
  toFun := M
  map_add' φ ψ := tendsto_nhds_unique (hu (φ+ψ))
    ((hu φ).add (hu ψ) |>.congr fun i ↦
      (map_add (windowCoefficient hs (Window.unit c) (r i) (v i) (L i)) φ ψ).symm)
  map_smul' t φ := tendsto_nhds_unique (hu (t • φ))
    ((hu φ).const_smul t |>.congr fun i ↦
      (map_smul (windowCoefficient hs (Window.unit c) (r i) (v i) (L i)) t φ).symm)

variable (q : Controlled π) (hv : ∀ i, q.p (v i) = 1)
  (hL : ∀ i x, ‖L i x‖ ≤ q.p x)

include hu hv hL in
theorem window_limit_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, ‖M φ‖ ≤ C * lOne n φ := by
  obtain ⟨C,hc,hC⟩ := (Window.unit c).cost_bound q
  refine ⟨C,hc,fun φ ↦ le_of_tendsto (hu φ).norm (Eventually.of_forall fun i ↦ ?_)⟩
  refine (hL i _).trans ?_
  rw [lOne_apply]
  simpa only [hv,mul_one] using (Window.unit c).smear_bound hs q hC (r i) φ (v i)

include hu hv hL in
theorem window_limit_continuous : Continuous M := by
  obtain ⟨C,_,hC⟩ := window_limit_bound hs hu q hv hL
  change Continuous (limitFunctional hs hu)
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  have h : Tendsto (fun φ ↦ C * lOne n φ) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_lOne n).tendsto 0).const_mul C
  exact squeeze_zero_norm hC h

end BMSZ.Howe.Scale
