import CombUnipotent.Analysis.CartanOrthogonalColumns

/-! # A normalized Cartan basis without choices of a metric as input -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

variable [FiniteDimensional ℂ V]


open Tangent Finset

omit [FiniteDimensional ℂ V] in
theorem paired_columns {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module ℝ W] (B : LinearMap.BilinForm ℝ W) (L : (ι → ℝ) →ₗ[ℝ] W)
    (hc : ∀ i j, B (L (Pi.single i 1)) (L (Pi.single j 1)) = if i = j then 1 else 0)
    (x y : ι → ℝ) : B (L x) (L y) = ∑ i, x i * y i := by
  have e (v : ι → ℝ) : L v = ∑ i, v i • L (Pi.single i 1) := by
    conv => lhs; rw [← univ_sum_single v,map_sum]
    apply sum_congr rfl
    intro i _
    rw [← map_smul,← Pi.single_smul,smul_eq_mul,mul_one]
  rw [e x,e y,map_sum B,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [map_smul B,LinearMap.smul_apply,map_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [map_smul,hc,ite_eq_left rfl,smul_eq_mul,smul_eq_mul,mul_one]
  intro j _ hji
  rw [map_smul,hc,ite_eq_right hji.symm,smul_zero]

variable (h : Matched C R) (H : Seed C R)

include h in
theorem Matched.exists_orthonormal :
    ∃ A : Basis H (Module.finrank ℝ (central H)),
      ∀ x y, hs C R (A.e x).val (A.e y).val = ∑ i, x i * y i := by
  obtain ⟨P,hp⟩ := (positive H h).orthogonalize
  obtain ⟨e,he⟩ := center_equiv H
  let A := P.basis e h.small
  exact ⟨A,paired_columns (hs C R) ((real C).subtype.comp A.e.toLinearMap)
    (P.hs_columns e h.small hp he)⟩

def Matched.orthonormal : Basis H (Module.finrank ℝ (central H)) :=
  (h.exists_orthonormal H).choose

theorem Matched.orthonormal_hs (x y) :
    hs C R ((h.orthonormal H).e x).val ((h.orthonormal H).e y).val =
      ∑ i, x i * y i :=
  (h.exists_orthonormal H).choose_spec x y

end BMSZ.Analysis.Polar.Lie
