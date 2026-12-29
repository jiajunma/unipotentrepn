import CombUnipotent.Orbit.Eigenflag.BilinearValue
import CombUnipotent.Orbit.Eigenflag.ScalarMinors

/-! # Products, powers and all minor equations at dual points -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

variable {F : E → V} {G : E → W} {x : V} {y : W}

theorem vector_value.apply [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {M : E → V →ₗ[ℂ] W} {N : V →ₗ[ℂ] W}
    (h : vector_value e a M N) (k : vector_value e a F x) :
    vector_value e a (fun b ↦ M b (F b)) (N (F 0) + M 0 x) :=
  h.bilinear k LinearMap.id

theorem vector_value.mul [FiniteDimensional ℂ V]
    {M L : E → Module.End ℂ V} {N K : Module.End ℂ V}
    (h : vector_value e a M N) (k : vector_value e a L K) :
    vector_value e a (fun b ↦ M b * L b) (N * L 0 + M 0 * K) :=
  h.bilinear k (LinearMap.mul ℂ _)

theorem vector_value.pow [FiniteDimensional ℂ V]
    {M : E → Module.End ℂ V} {N : Module.End ℂ V}
    (h : vector_value e a M N) (n : ℕ) :
    vector_value e a (fun b ↦ M b ^ n) (power_variation (M 0) N n) := by
  induction n with
  | zero => simpa only [pow_zero,power_variation] using vector_value.const e a (1 : Module.End ℂ V)
  | succ n ih => simpa only [pow_succ',power_variation] using h.mul ih

/-- All size n+1 determinants vanish at any dual point of
the reduced locus satisfying the ordinary rank bound. -/
theorem vector_value.minors [FiniteDimensional ℂ W]
    {M : E → V →ₗ[ℂ] W} {N : V →ₗ[ℂ] W} {n : ℕ}
    (h : vector_value e a M N) (ha : polynomial_velocity (vanishing_set e S) a)
    (hm : ∀ b ∈ S, finrank ℂ (range (M b)) ≤ n) : minor_equations (M 0) N n := by
  intro p v
  let H (b : E) := Matrix.of fun i j ↦ p (M b (v j)) i
  let D : Matrix _ _ (TrivSqZeroExt ℂ ℂ) :=
    Matrix.of fun i j ↦ (p (M 0 (v j)) i,p (N (v j)) i)
  have he : dual_value e a (fun b ↦ (H b).det) D.det := by
    apply dual_value.det
    intro i j
    exact h ((LinearMap.proj i) ∘ₗ p ∘ₗ LinearMap.applyₗ (v j))
  exact he.zero_on ha (fun b hb ↦ scalar_minors_iff.mpr (hm b hb) p v)

end BMSZ.Orbit.Eigenflag
