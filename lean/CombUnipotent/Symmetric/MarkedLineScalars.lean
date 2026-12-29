import CombUnipotent.Symmetric.MarkedSimpleAction
import CombUnipotent.Symmetric.MarkedRayPrimitive
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Weak derivatives of scalar orbits and the two chain conditions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Counting BMSZ.Counting.Symmetric.Marked

theorem deriv_of_subgroup {G : Type} [Group G] [TopologicalSpace G] (χ : G →* ℂ)
    (hc : Continuous χ) (γ : ℝ → G) (hγ : Continuous γ) (h₀ : γ 0 = 1)
    (hm : ∀ s t, γ (s + t) = γ s * γ t) :
    HasDerivAt (fun t ↦ χ (γ t)) (deriv (fun t ↦ χ (γ t)) 0) 0 := by
  exact (BMSZ.Analysis.OpenCell.Compact.OneParam.differentiable
    (fun t : ℝ ↦ χ (γ t)) (hc.comp hγ)
    (by rw [h₀, map_one])
    (fun s t ↦ by rw [hm s t, map_mul]) 0).hasDerivAt

theorem weak_scalar_mul {f : ℝ → ℂ} {d : ℂ} (hd : HasDerivAt f d 0) (x : ℂ) (L : ℂ →L[ℂ] ℂ) :
    HasDerivAt (fun t : ℝ ↦ L (f t * x)) (L (d * x)) 0 := by
  have hL : ∀ z : ℂ, L (z * x) = z * L x := fun z => L.map_smul z x
  simpa only [hL] using hd.mul_const (L x)

theorem unique_weak_scalar {f : ℝ → ℂ} (d e : End ℂ ℂ)
    (hd : ∀ x : ℂ, ∀ L : ℂ →L[ℂ] ℂ, HasDerivAt (fun t : ℝ ↦ L (f t * x)) (L (d x)) 0)
    (he : ∀ x : ℂ, ∀ L : ℂ →L[ℂ] ℂ, HasDerivAt (fun t : ℝ ↦ L (f t * x)) (L (e x)) 0) :
    d = e := by
  apply LinearMap.ext
  intro x
  have h := (hd x (ContinuousLinearMap.id ℂ ℂ)).unique (he x (ContinuousLinearMap.id ℂ ℂ))
  simpa using h

theorem scalar_sum_apply {I : Type} [Fintype I] (a d : I → ℂ) (x : ℂ) :
    (∑ j, a j • (d j • (LinearMap.id : End ℂ ℂ))) x = (∑ j, a j * d j) * x := by simp [LinearMap.sum_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

theorem finite_submodules_acc {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (P : Submodule ℂ E → Prop) :
    WellFounded ((· > ·) : {M : Submodule ℂ E // P M} → _ → Prop) := by
  let f : {M : Submodule ℂ E // P M} → ℕ :=
    fun M => finrank ℂ E - finrank ℂ M.val
  refine (InvImage.wf f Nat.lt_wfRel.wf).mono (fun s t h => ?_)
  change finrank ℂ E - finrank ℂ s.val < finrank ℂ E - finrank ℂ t.val
  have hlt : finrank ℂ t.val < finrank ℂ s.val :=
    Submodule.finrank_lt_finrank_of_lt (show t.val < s.val from h)
  have hle : finrank ℂ s.val ≤ finrank ℂ E := Submodule.finrank_le s.val
  omega

theorem finite_submodules_dcc {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (P : Submodule ℂ E → Prop) :
    WellFounded ((· < ·) : {M : Submodule ℂ E // P M} → _ → Prop) := by
  refine (InvImage.wf (fun M : {M : Submodule ℂ E // P M} => finrank ℂ M.val) Nat.lt_wfRel.wf).mono ?_
  intro s t h
  exact Submodule.finrank_lt_finrank_of_lt (show s.val < t.val from h)

theorem one_parameter_of_additive {E : Type} [AddCommGroup E] [Module ℝ E] {G : Type} [Group G]
    (e : E → G) (h₀ : e 0 = 1) (hm : ∀ v w, e (v + w) = e v * e w) (v : E) :
    e ((0 : ℝ) • v) = 1 ∧ ∀ s t : ℝ, e ((s + t) • v) = e (s • v) * e (t • v) := by
  constructor
  · rw [zero_smul, h₀]
  · intro s t
    rw [add_smul]
    exact hm _ _

theorem derivative_scalar_apply {E : Type} [AddCommGroup E] [Module ℝ E] {G : Type} [Group G]
    (e : E → G) (χ : G →* ℂ) (v : E) (z : ℂ) (hd : HasDerivAt (fun t : ℝ ↦ χ (e (t • v))) z 0)
    (x : ℂ) :
    (deriv (fun t : ℝ ↦ χ (e (t • v))) 0 • (LinearMap.id : End ℂ ℂ)) x = z * x := by
  rw [hd.deriv]
  simp

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
