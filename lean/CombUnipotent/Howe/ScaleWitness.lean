import CombUnipotent.Howe.FrequencyExclude
import CombUnipotent.Howe.ScaleComparison
import CombUnipotent.Howe.TraceWitness

/-!
# Failure of polynomial growth yields a noncontractible support point

Use the forward transform in the trace localization theorem. Its
coordinate multipliers determine the directional multiplier without
any change of scale or convention for the coadjoint action.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Filter Topology Analysis.OpenCell.Frechet Analysis.Heisenberg.Fourier
open scoped SchwartzMap LineDeriv ContDiff

variable {n : ℕ}

def multiplier (b : ℂ) (w x : Box n) : ℂ := b * (↑(∑ j, x j * w j) : ℂ)

theorem multiplier_smooth (b : ℂ) (w : Box n) :
    ContDiff ℝ ∞ (multiplier b w) := by
  let L : Box n →ₗ[ℝ] ℝ := {
    toFun := fun x ↦ ∑ j, x j * w j
    map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro z x; simp [Finset.mul_sum, mul_assoc] }
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp L.toContinuousLinearMap.contDiff)

variable (f : 𝓢(Box n, ℂ) ≃L[ℂ] 𝓢(Box n, ℂ))
  (b : ℂ) (hf : ∀ i φ x, f.symm (∂_{axis i} (f φ)) x = b * (x i : ℂ) * φ x)

include hf in
theorem multiplier_identity (w : Box n) (φ : 𝓢(Box n, ℂ)) (x : Box n) :
    f.symm (direction w (f φ)) x = multiplier b w x * φ x := by
  rw [direction, map_sum, sum_apply]
  simp only [map_smul, smul_apply, smul_eq_mul, hf, multiplier,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {G E F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (F →L[ℂ] F)}
  {D : Fin n → E →L[ℂ] E} {T : E →L[ℂ] F}
  {p : Controlled σ} {q : Controlled π}
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  (c : Coordinates G B n)
  (hs : ∀ x, Continuous fun g ↦ π g x) (ht : ∀ y, Continuous fun g ↦ σ g y)
  (he : ∀ g x, T (π g x) = σ g (T x)) (hd : ∀ j, Generates π (c.d j) (D j))

theorem raw_multiplier (i : Fin n) (φ : 𝓢(Box n, ℂ)) (x : Box n) :
    (raw n).symm (∂_{axis i} (raw n φ)) x = phase * (x i : ℂ) * φ x := by
  have hg : Function.HasTemperateGrowth (fun ξ : Box n ↦ ξ i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasTemperateGrowth
  rw [derivative_raw, ContinuousLinearEquiv.symm_apply_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, Complex.real_smul, smul_eq_mul, mul_assoc]

include ht he hd in
theorem Failure.witness [SeparatingDual ℂ E] (a : Failure T p q D) :
    ∃ (L : ℕ → E →L[ℂ] ℂ) (M : 𝓢(Box n, ℂ) →L[ℂ] ℂ) (ξ : Box n) (ε : ℝ),
      (∀ i x, ‖L i x‖ ≤ q.p x) ∧
      (∀ φ, Tendsto (fun i ↦ L i ((Window.unit c).smear hs (a.r i) φ (a.v i))) along (𝓝 (M φ))) ∧
      Frequency.At (fun φ ↦ M (raw n φ)) ξ ∧ 0 < ε ∧
      ∀ g, ¬ ∀ j, ‖∑ k, ξ k * c.adjoint g (axis j) k‖ < ε := by
  let f := raw n
  let b := phase
  choose L hL hl using fun i ↦ norming q.cont (a.v i)
  obtain ⟨m, hm⟩ := scalar_limit c hs q a.r a.norm L hL
  have hmc : Continuous m := window_limit_continuous hs hm q a.norm hL
  let M : 𝓢(Box n, ℂ) →L[ℂ] ℂ := ⟨m, hmc⟩
  have hr : Tendsto a.r along (𝓝[>] 0) := a.tends.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨φ, hφ⟩ := limit_nonzero hd hr a.pos a.deriv hL (fun i ↦ (hl i).trans (a.norm i)) hm
  obtain ⟨ξ,hξ'⟩ := forward_witness m hmc (fun h ↦ hφ (by rw [h]; rfl))
  have hξ : Frequency.At (fun ψ ↦ M (raw n ψ)) ξ := by
    intro U hu
    obtain ⟨ψ,_,hp,hψ⟩ := hξ' U hu
    exact ⟨ψ,hp,hψ⟩
  obtain ⟨l,hu⟩ := translated_limit c hs q a.r a.norm
  have h₀ : 0 < Frequency.rate (Fin n)/2 := half_pos Frequency.rate_pos
  have h₁ : 0 < ‖b‖+1 := by positivity
  refine ⟨L,M,ξ,_,hL,hm,hξ,div_pos h₀ h₁, fun g hg ↦ ?_⟩
  let w (j : Fin n) := c.adjoint g (axis j)
  refine frequency_exclusion f (fun j ↦ direction (w j)) (fun j ↦ multiplier b (w j))
    (fun j ↦ multiplier_identity f b raw_multiplier (w j)) (fun j ↦ multiplier_smooth _ _)
    M hξ (l g) (a.inequality c hs ht he hd hu g) (limit_bound a.norm hu g)
    (q.pos g).le (dominated hL hm hu g) ?_
  intro j
  rw [multiplier, norm_mul, Complex.norm_real]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)) ((lt_div_iff₀' h₁).mp (hg j))

end BMSZ.Howe.Scale
