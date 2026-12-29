import CombUnipotent.Symmetric.MarkedCommonCompact
import CombUnipotent.Symmetric.MarkedPlaneAction

/-! # Two actual curves spanning both root spaces -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {u : ℂ} (hu : u * conj u = 1)

def rotationPair (hu : u * conj u = 1) (t : ℝ) : UnitBlock :=
  ⟨((Real.cos t : ℂ), u * (Real.sin t : ℂ)), unitPair_rotation hu t⟩

theorem rotation_zero : rotationPair hu 0 = 1 := by
  apply Subtype.ext
  change ((Real.cos 0 : ℂ), u * (Real.sin 0 : ℂ)) = (1, 0)
  simp

theorem rotation_continuous : Continuous (rotationPair hu) := by
  unfold rotationPair
  apply Continuous.subtype_mk
  apply Continuous.prodMk <;> fun_prop

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
  {n : ℕ} {ρ : G →* V ≃ₗ[ℂ] V} {φ : G →* ℂ}
  (B : Basis (Fin n) ℂ V) {i j : Fin n} (hij : i ≠ j)

include hij in
theorem commonCompact_of_scale (C : Basis (Fin n) ℂ V) (t : Fin n → ℂˣ)
    (ht : ∀ k, C k = (t k : ℂ) • B k) (h : commonCompact ρ φ C (root C i j)) :
    commonCompact ρ φ B (root B i j) := by
  obtain ⟨K, hk, hi, hj⟩ := (commonCompact_iff ρ φ C hij).mp h
  rw [commonCompact, root_neg]
  exact ⟨K, hk, fun _ hf ↦ root_mem_of_scale B C hij t ht _ hi hf,
    fun _ hf ↦ root_mem_of_scale B C hij.symm t ht _ hj hf⟩

variable (f : UnitBlock →* G) (hc : Continuous f)
  (hρ : ∀ p, ρ (f p) = planeAction B hij p) (hφ : ∀ p, φ (f p) = 1)
include hc hρ hφ

theorem rotation_velocity (hu : u * conj u = 1) :
    Velocity ρ φ f.range (planeDir B i j u) := by
  refine ⟨fun t ↦ f (rotationPair hu t), hc.comp (rotation_continuous hu),
    by simp only [rotation_zero, map_one], fun t ↦ ⟨_, rfl⟩, ?_, ?_⟩
  · simp_rw [hφ]
    exact differentiableAt_const _
  · intro v ℓ
    have he (t : ℝ) : ρ (f (rotationPair hu t)) v =
        planeAct B i j (Real.cos t : ℂ) (u * (Real.sin t : ℂ)) v := by
      rw [hρ]
      rfl
    simp_rw [he]
    exact plane_derivative B i j (rotation_derivatives u).1 (rotation_derivatives u).2 v ℓ

theorem commonCompact_of_plane : commonCompact ρ φ B (root B i j) := by
  have : CompactSpace UnitBlock := ⟨unitBlock_compact⟩
  rw [commonCompact_iff ρ φ B hij]
  refine ⟨f.range, isCompact_range hc, plane_span B i j _ ?_ ?_⟩
  · exact Submodule.subset_span (rotation_velocity B hij f hc hρ hφ (u := 1) (by simp))
  · exact Submodule.subset_span (rotation_velocity B hij f hc hρ hφ (u := Complex.I)
      (by rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]))

end BMSZ.Counting.Symmetric.Marked.Cartan
