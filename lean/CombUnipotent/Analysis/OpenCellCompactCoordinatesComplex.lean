import CombUnipotent.Analysis.OpenCellCompactCoordinatesContinuous

/-! # Reconstruction of the full real isometry group from the two extra operators -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
namespace MatrixCoordinates
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {T : S.G →* (D →L[ℝ] D)} (C : MatrixCoordinates S T)

/-- Matching the real alternating or symmetric form and the two auxiliary operators
on a defining space. -/
structure Forms {I : Type*} (F : D → D → ℝ) (A : I → D →ₗ[ℝ] D) : Prop where
  form : ∀ x y, F (C.e x) (C.e y) = (S.space.B x (S.space.J y)).re
  imag : ∃ i, ∀ x, A i (C.e x) = C.e (Complex.I • x)
  real : ∃ i, ∀ x, A i (C.e x) = C.e (S.space.J x)

omit [FiniteDimensional ℝ D] in
theorem recover {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : V ≃ₗ[ℝ] V) (h : ∀ x, L (Complex.I • x) = Complex.I • L x) :
    ∃ Q : V ≃ₗ[ℂ] V, ∀ x, Q x = L x := by
  refine ⟨{
    toFun := L
    invFun := L.symm
    left_inv := L.left_inv
    right_inv := L.right_inv
    map_add' := map_add L
    map_smul' := ?_ }, fun _ ↦ rfl⟩
  intro z x
  change L (z • x) = z • L x
  rw [← Complex.re_add_im z,add_smul,add_smul,mul_smul,mul_smul,
    Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,map_add,map_smul,map_smul,h]

omit [FiniteDimensional ℝ D] in
theorem preserves (L : S.V ≃ₗ[ℂ] S.V)
    (hJ : ∀ x, S.space.J (L x) = L (S.space.J x))
    (h : ∀ x y, (S.space.B (L x) (S.space.J (L y))).re =
      (S.space.B x (S.space.J y)).re) : L ∈ S.space.realGroup := by
  have he (x y) : (S.space.B (L x) (L y)).re = (S.space.B x y).re := by
    obtain ⟨z,rfl⟩ := S.space.J_surjective y
    rw [← hJ]
    exact h x z
  refine ⟨fun x y ↦ Complex.ext (he x y) ?_,hJ⟩
  have hx := he (Complex.I • x) y
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.I_mul_re,neg_inj] at hx
  exact hx

end MatrixCoordinates

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
