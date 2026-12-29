import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exponential tests and contraction on positive weights -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Filter Topology
open scoped Real
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The exponential argument of Definition 2.4(a) at the half-neutral element. -/
theorem integral_half (v : V) :
    (2 * π * Complex.I : ℂ) • ((2 : ℂ)⁻¹ • v) = (π * Complex.I : ℂ) • v := by rw [smul_smul, show (2 * π * Complex.I : ℂ) * (2 : ℂ)⁻¹ = π * Complex.I by ring]

/-- The kernel of the scalar exponential, with the normalization of Counting v4. -/
theorem exp_pi_I_iff (a : ℂ) :
    Complex.exp (π * Complex.I * a) = 1 ↔ ∃ n : ℤ, a = 2 * (n : ℂ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hne : (π : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    apply mul_left_cancel₀ hne
    calc
      (π : ℂ) * Complex.I * a = (n : ℂ) * (2 * π * Complex.I) := hn
      _ = (π : ℂ) * Complex.I * (2 * (n : ℂ)) := by ring
  · rintro ⟨n, ha⟩
    refine ⟨n, ?_⟩
    rw [ha]
    ring

/-- Evaluation of the norm-convergent operator series on a single eigenvector. -/
theorem exp_on_weight [CompleteSpace V] (T : V →L[ℂ] V) {a : ℂ} {v : V} (hv : T v = a • v) :
    NormedSpace.exp T v = Complex.exp a • v := by
  have hp : ∀ n : ℕ, (T ^ n) v = (a ^ n) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' T]
      change T ((T ^ n) v) = (a ^ (n + 1)) • v
      rw [ih, map_smul, hv, smul_smul, pow_succ]
  have hT := hasSum_apply (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T) v
  rw [Complex.exp_eq_exp_ℂ]
  apply hT.unique
  change HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((T ^ n) v))
    (NormedSpace.exp a • v)
  simpa only [hp, smul_smul, smul_eq_mul] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v

theorem exp_negative_nat {j : ℕ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => Complex.exp (-(n : ℂ) * j)) atTop (𝓝 0) := by
  have h : ‖Complex.exp (-(j : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using hj
  simp_rw [neg_mul, ← mul_neg, Complex.exp_natCast_mul]
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one h

theorem decay_span (T : ℕ → V →ₗ[ℂ] V) (s : Set V)
    (hs : ∀ x ∈ s, Tendsto (fun n => T n x) atTop (𝓝 0)) {v : V} (hv : v ∈ Submodule.span ℂ s) :
    Tendsto (fun n => T n v) atTop (𝓝 0) := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simpa only [map_zero] using (tendsto_const_nhds (x := (0 : V)) (f := (atTop : Filter ℕ)))
  | add x y _ _ hx hy => simpa only [map_add, zero_add] using hx.add hy
  | smul a x _ hx => simpa only [map_smul, smul_zero] using hx.const_smul a

theorem attract_fixed (T : ℕ → V →ₗ[ℂ] V) {x y : V} (fix : ∀ n, T n x = x)
    (hd : Tendsto (fun n => T n (y - x)) atTop (𝓝 0)) :
    Tendsto (fun n => T n y) atTop (𝓝 x) := by
  have hx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  simpa only [map_sub, fix, sub_add_cancel, zero_add] using hd.add hx

omit [NormedSpace ℂ V] in
/-- A continuous function has the same central value on a limit of conjugates. -/
theorem closed_central_value {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] (P : V → G)
    (hc : Continuous P) {x : V} {z : G} (hz : z ∈ Subgroup.center G) (v : ℕ → V) (g : ℕ → G)
    (hv : Tendsto v atTop (𝓝 x)) (he : ∀ n, P (v n) = g n * z * (g n)⁻¹) :
    P x = z := by
  have h : ∀ n, P (v n) = z := by
    intro n
    rw [he n, Subgroup.mem_center_iff.mp hz (g n), mul_assoc, mul_inv_cancel, mul_one]
  have h₁ : Tendsto (P ∘ v) atTop (𝓝 (P x)) := (hc.tendsto x).comp hv
  have h₂ : Tendsto (P ∘ v) atTop (𝓝 z) := by
    have heq : P ∘ v = fun _ => z := funext h
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h₁ h₂

theorem fixed_on_span (T : V →ₗ[ℂ] V) (s : Set V) (hs : Submodule.span ℂ s = ⊤)
    (ht : ∀ v ∈ s, T v = v) :
    ∀ v, T v = v := by
  intro v
  have hv : v ∈ Submodule.span ℂ s := by
    rw [hs]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => exact ht x hx
  | zero => exact map_zero T
  | add x y hx hy ihx ihy => rw [map_add, ihx, ihy]
  | smul a x hx ihx => rw [map_smul, ihx]

end BMSZ.Counting.Analytic
