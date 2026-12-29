import CombUnipotent.Analysis.NativePolarTriangle

/-! # A uniform additive error in the Cartan mass triangle inequality -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.PolarBound

open Matrix Finset RootDensity BMSZ.ClassicalSpace Polar Polar.Lie Real
open scoped Matrix.Norms.Operator

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} (H : Seed C R)
  {G : Type} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

omit [FiniteDimensional ℂ V] in
theorem weights (t : Coord R.rank) :
    volume (H.weight t) = exp (R.copies * mass t) := by
  let f : ℝ → ℝ := fun a ↦ max 0 a
  have h (x : ℝ) : f x + f (-x) = |x| := by
    unfold f
    rcases le_total 0 x with hx|hx
    · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
    rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]
  have he : ∑ i, f (Weights.axis t (H.spectrum.enum i)) = R.copies * mass t := by
    rw [H.spectrum.enum.sum_comp (fun a ↦ f (Weights.axis t a)), Weights.sum_axes]
    simp only [h, show f 0 = 0 by simp [f], mul_zero, add_zero, mass]
  rw [← he, exp_sum]
  apply prod_congr rfl
  intro i _
  rw [Seed.weight, show ∀ x : ℝ, max 1 (exp x) = exp (f x) from fun x ↦ by
    unfold f
    rw [exp_monotone.map_max, exp_zero]]

def matrix : G →* Mat V :=
  (LinearMap.toMatrixAlgEquiv H.D.b).toMonoidHom.comp (op M)

theorem matrix_continuous (hn : M.Native) : Continuous (matrix H M) := by
  let L := (matrices C).symm.trans ((LinearMap.toMatrixAlgEquiv H.D.b).restrictScalars ℝ)
  have h : matrix H M = L ∘ mat M := by
    ext g : 1
    exact congrArg (LinearMap.toMatrixAlgEquiv H.D.b) ((matrices C).symm_apply_apply (op M g)).symm
  rw [h]
  exact L.toLinearMap.continuous_of_finiteDimensional.comp (mat_cont M hn)

theorem matrix_axis (t : Coord R.rank) : matrix H M (H.radial M t) = diag (H.weight t) := by
  change LinearMap.toMatrix H.D.b H.D.b (op M (H.radial M t)) = _
  rw [Polar.Lie.Basis.op_radial]
  ext i j
  rw [LinearMap.toMatrix_apply, H.scale_basis, map_smul]
  simp [diag, Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
  split <;> simp_all

end BMSZ.Analysis.SectionTen.PolarBound

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open RootDensity PolarBound Polar Real

variable (A : ClassicalGroup)

theorem mass_inverse (g : A.G) : mass (A.native.coord g⁻¹) = mass (A.native.coord g) := by
  change mass (A.matrix.coord A.sig A.native.matched.fits (A.native.cover.proj g⁻¹)) =
    mass (A.matrix.coord A.sig A.native.matched.fits (A.native.cover.proj g))
  rw [map_inv, A.matrix.coord_inv]

/-- Only a uniform additive error is needed to control the weighted
spherical mean. The constant depends on the fixed matrix model. -/
theorem mass_triangle :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ g h : A.G, mass (A.native.coord (g*h)) ≤
      b + mass (A.native.coord g) + mass (A.native.coord h) := by
  let X := A.native.model
  let H := X.matched.seed
  let d (g : A.H) := H.weight (A.matrix.coord A.sig X.matched.fits g)
  let ρ := PolarBound.matrix H A.matrix
  have hk (g : A.H) : ∃ k l : A.matrix.compact, ρ g = ρ k * diag (d g) * ρ l := by
    obtain ⟨k, l, hg⟩ := (X.factors g).2
    refine ⟨k, l, ?_⟩
    conv_lhs => rw [hg, map_mul, map_mul]
    rw [show ρ (X.torus _) = diag (d g) from matrix_axis H A.matrix _]
  have := X.compact
  obtain ⟨c, hc, ht⟩ := volume_mul ρ (matrix_continuous H A.matrix X.native) d
    (fun _ _ ↦ (exp_pos _).le) hk
  have hm : 0 < A.sig.kind.mult := Positive.Data.mult_pos _
  refine ⟨log c / A.sig.kind.mult, div_nonneg (log_nonneg hc) hm.le, fun g h ↦ ?_⟩
  have he (x) : volume (d (A.native.cover.proj x)) =
      exp (A.sig.kind.mult * mass (A.native.coord x)) := by
    rw [← A.sig.copies_eq]
    exact weights H _
  specialize ht (A.native.cover.proj g) (A.native.cover.proj h)
  rw [← map_mul, he, he, he] at ht
  apply (mul_le_mul_iff_right₀ hm).mp
  apply exp_le_exp.mp
  rw [mul_add, mul_add, mul_div_cancel₀ _ hm.ne', exp_add, exp_add,
    exp_log (zero_lt_one.trans_le hc)]
  exact ht

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
