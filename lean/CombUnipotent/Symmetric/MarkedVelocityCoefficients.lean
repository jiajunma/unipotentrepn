import CombUnipotent.Symmetric.MarkedMatrixVelocity
import CombUnipotent.Symmetric.MarkedLinearLie
import CombUnipotent.Symmetric.MarkedUnitaryLie
import CombUnipotent.Symmetric.MarkedMatrixTopology
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Coordinates and real changes of parameter -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan.Complexification

theorem Velocity.rescale {G : Type*} [Group G] [TopologicalSpace G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : G →* V ≃ₗ[ℂ] V} {φ : G →* ℂ} {K : Subgroup G} {X : End ℂ V}
    (h : Velocity ρ φ K X) (r : ℝ) :
    Velocity ρ φ K ((r : ℂ) • X) := by
  obtain ⟨c, hc, h0, hK, hφ, hd⟩ := h
  have hr : HasDerivAt (fun t : ℝ ↦ r * t) r 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul r
  refine ⟨fun t ↦ c (r * t), hc.comp (continuous_const.mul continuous_id), by simp [h0], fun t ↦ hK _,
    (hφ.hasDerivAt.scomp_of_eq 0 hr (by simp)).differentiableAt, ?_⟩
  intro v ℓ
  simpa only [Function.comp_def, LinearMap.smul_apply, map_smul, smul_eq_mul, Complex.real_smul]
    using! (hd v ℓ).scomp_of_eq 0 hr (by simp)

theorem matrix_continuousMul_of_formula {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V)
    (hmul : ∀ g h, Frame.coordinates B (g * h) = Frame.coordinates B g * Frame.coordinates B h) :
    letI := Frame.matrixTopology B
    ContinuousMul (V ≃ₗ[ℂ] V) := by
  letI := Frame.matrixTopology B
  refine ⟨continuous_induced_rng.mpr ?_⟩
  change Continuous (fun p : (V ≃ₗ[ℂ] V) × (V ≃ₗ[ℂ] V) ↦ Frame.coordinates B (p.1 * p.2))
  simp_rw [hmul]
  exact ((Frame.coordinates_continuous B).comp continuous_fst).matrix_mul
    ((Frame.coordinates_continuous B).comp continuous_snd)

theorem dual_normalize {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    {v : V} (hv : v ≠ 0) :
    ∃ ℓ : Dual ℂ V, ℓ v = 1 := by
  classical
  have h : ∃ i : Fin n, B.repr v i ≠ 0 := by
    by_contra h'
    push_neg at h'
    apply hv
    apply B.repr.injective
    ext j
    simpa using h' j
  obtain ⟨i, hi⟩ := h
  refine ⟨(B.repr v i)⁻¹ • B.coord i, ?_⟩
  change (B.repr v i)⁻¹ * B.repr v i = 1
  exact inv_mul_cancel₀ hi

theorem MatrixDerivative.intertwine_apply {G : Type*} [Group G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : G →* V ≃ₗ[ℂ] V} {c : ℝ → G} {X : End ℂ V} (h : MatrixDerivative ρ c X)
    (J : V →ₗ⋆[ℂ] V) (hc : ∀ t v, J (ρ (c t) v) = ρ (c t) (J v)) (v : V) (ℓ : Dual ℂ V) :
    ℓ (J (X v)) = ℓ (X (J v)) := by
  let L : Dual ℂ V := {
    toFun := fun w ↦ conj (ℓ (J w)),
    map_add' := by intros; simp only [map_add],
    map_smul' := by intros; simp only [map_smulₛₗ, map_smul, smul_eq_mul,
      map_mul, starRingEnd_self_apply, RingHom.id_apply] }
  have d := (h v L).star
  change HasDerivAt (fun t ↦ conj (conj (ℓ (J (ρ (c t) v))))) (conj (conj (ℓ (J (X v))))) 0 at d
  simp only [starRingEnd_self_apply, hc] at d
  exact d.unique (h (J v) ℓ)

end BMSZ.Counting.Symmetric.Marked.Cartan
