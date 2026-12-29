import CombUnipotent.Orbit.Eigenflag.ChartTangent

/-! # Polynomial identities and rank bounds at ordinary points of the closure -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap
variable {σ : Type*} {E V W : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f : E → ℂ} {t : TrivSqZeroExt ℂ ℂ} {z : E}

/-- The point satisfies every polynomial vanishing on the set. -/
def in_hull (e : E ≃ₗ[ℂ] (σ → ℂ)) (S : Set E) (z : E) : Prop :=
  ∀ p ∈ vanishing_set e S, MvPolynomial.aeval (e z) p = 0

theorem dual_value.vanish_at (h : dual_value e a f t)
    (hz : in_hull e S z) (hf : ∀ y ∈ S, f y = 0) : f z = 0 := by
  obtain ⟨p,hp,_⟩ := h
  exact (hp z).symm.trans (hz p (fun y hy ↦ (hp y).trans (hf y hy)))

theorem vector_value.vanish_at {F : E → V} {v : V}
    (h : vector_value e a F v) (hz : in_hull e S z)
    (hf : ∀ y ∈ S, F y = 0) : F z = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  exact (h l).vanish_at hz (fun y hy ↦ by rw [hf y hy,map_zero])

theorem vector_value.rank_at [FiniteDimensional ℂ W]
    {M : E → V →ₗ[ℂ] W} {N : V →ₗ[ℂ] W} {n : ℕ}
    (h : vector_value e a M N) (hz : in_hull e S z)
    (hm : ∀ b ∈ S, finrank ℂ (range (M b)) ≤ n) :
    finrank ℂ (range (M z)) ≤ n := by
  apply scalar_minors_iff.mp
  intro p v
  let H (b : E) := Matrix.of fun i j ↦ p (M b (v j)) i
  let D : Matrix _ _ (TrivSqZeroExt ℂ ℂ) :=
    Matrix.of fun i j ↦ (p (M 0 (v j)) i,p (N (v j)) i)
  have he : dual_value e a (fun b ↦ (H b).det) D.det := by
    apply dual_value.det
    intro i j
    exact h ((LinearMap.proj i) ∘ₗ p ∘ₗ LinearMap.applyₗ (v j))
  exact he.vanish_at hz (fun b hb ↦ scalar_minors_iff.mpr (hm b hb) p v)

end BMSZ.Orbit.Eigenflag
