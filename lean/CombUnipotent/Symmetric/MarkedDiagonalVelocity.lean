import CombUnipotent.Symmetric.MarkedCircleDifferential

/-! # Recovering all diagonal velocities from matrix coefficients -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {n : ℕ}
  {ρ : G →* V ≃ₗ[ℂ] V} {x : Marked n} {u : Bool} (B : Basis (Fin n) ℂ V)

theorem ray_derivative (v : x.motions u) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ values (ray (t • v)) i) (v.val i) 0 := by
  change HasDerivAt (fun t : ℝ ↦ Complex.exp (t • v.val i)) _ _
  simpa [Algebra.smul_def] using RealTorus.exp_curve (v.val i) 0

theorem derivative_of_ray {c : ℝ → G} (v : x.motions u)
    (hc : ∀ t i, ρ (c t) (B i) = values (ray (t • v)) i • B i) :
    MatrixDerivative ρ c (diagonalMap B v.val) := by
  apply derivative_basis B
  intro i ℓ
  simp_rw [hc, diagonalMap_apply, map_smul, smul_eq_mul]
  exact (ray_derivative v i).mul_const _

theorem derivative_on_lines {c : ℝ → G} {X : End ℂ V} (h : MatrixDerivative ρ c X)
    (z : ℝ → x.torus u) (he : ∀ t i, ρ (c t) (B i) = values (z t) i • B i)
    (i : Fin n) (ℓ : Dual ℂ V) :
    HasDerivAt (fun t ↦ values (z t) i * ℓ (B i)) (ℓ (X (B i))) 0 := by
  simpa only [he, map_smul, smul_eq_mul] using h (B i) ℓ

theorem diagonal_derivative {c : ℝ → G} {X : End ℂ V} (h : MatrixDerivative ρ c X)
    (z : ℝ → x.torus u) (he : ∀ t i, ρ (c t) (B i) = values (z t) i • B i) (i : Fin n) :
    HasDerivAt (fun t ↦ values (z t) i) (B.coord i (X (B i))) 0 := by
  have hb : B.coord i (B i) = 1 := by simp [Basis.coord_apply]
  simpa only [hb, mul_one] using derivative_on_lines B h z he i (B.coord i)

theorem velocity_to_diagonal {c : ℝ → G} {X : End ℂ V} (h : MatrixDerivative ρ c X)
    (h₀ : c 0 = 1) (z : ℝ → x.torus u) (hz : ∀ t, z t ∈ x.circleGroup u)
    (he : ∀ t i, ρ (c t) (B i) = values (z t) i • B i) :
    ∃ v ∈ x.circleDirections u, diagonalMap B v = X := by
  let v := fun i ↦ B.coord i (X (B i))
  have h1 : z 0 = 1 := by
    apply torus_ext
    intro i
    apply smul_left_injective ℂ (B.ne_zero i)
    dsimp only
    rw [← he, h₀, map_one]
    exact (one_smul ℂ (B i)).symm
  have hd (i : Fin n) : HasDerivAt (fun t ↦ values (z t) i) (v i) 0 :=
    diagonal_derivative B h z he i
  refine ⟨v, curve_directions h1 hz hd, B.ext ?_⟩
  intro i
  rw [diagonalMap_apply, B.ext_elem_iff]
  intro j
  change B.coord j (v i • B i) = B.coord j (X (B i))
  rw [map_smul, smul_eq_mul]
  exact ((hd i).mul_const _).unique (derivative_on_lines B h z he i (B.coord j))

end BMSZ.Counting.Symmetric.Marked.Cartan
