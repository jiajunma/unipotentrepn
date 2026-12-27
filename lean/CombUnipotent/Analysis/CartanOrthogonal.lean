import CombUnipotent.Analysis.CartanOrthogonalBasis

/-! # Orthogonality of the compact adjoint action in normalized root coordinates -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

variable [FiniteDimensional ℂ V]


open scoped Matrix.Norms.Operator
open Matrix Tangent

variable {G : Type*} [Group G] [TopologicalSpace G]
  (M : C.MatrixModel G) (hn : M.Native)

theorem Basis.rotation_image {m : ℕ} (A : Basis H m) (k : M.compact) (w : Space R m) :
    let T := A.frame M hn
    (A.e (rotation T.ρ T.Φ T.read (k:G) *ᵥ w)).val =
      op M (k:G)⁻¹ * (A.e w).val * op M k := by
  intro T
  apply (matrices C).injective
  rw [map_mul,map_mul]
  exact rotation_conj T.ρ T.Φ T.read T.read_apply T.stable k w

theorem Matched.orthogonalFrame (h : Matched C R) (H : Seed C R) (M : C.MatrixModel G)
    (hn : M.Native) :
    let T := (h.orthonormal H).frame M hn
    ∀ k : M.compact, (rotation T.ρ T.Φ T.read (k:G))ᵀ * rotation T.ρ T.Φ T.read (k:G) = 1 := by
  intro T k
  let A := h.orthonormal H
  let Q := rotation T.ρ T.Φ T.read (k:G)
  have he (x y) : ∑ i, (Q *ᵥ x) i * (Q *ᵥ y) i = ∑ i, x i * y i := by
    rw [← h.orthonormal_hs H,← h.orthonormal_hs H]
    change hs C R (A.e (Q *ᵥ x)).val (A.e (Q *ᵥ y)).val = _
    have hx : (A.e (Q *ᵥ x)).val = _ := A.rotation_image M hn k x
    have hy : (A.e (Q *ᵥ y)).val = _ := A.rotation_image M hn k y
    rw [hx,hy,hs_conj]
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have hh := he (Pi.single i 1) (Pi.single j 1)
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
  refine hh.trans ?_
  simp [Pi.single_apply,eq_comm]

end BMSZ.Analysis.Polar.Lie
