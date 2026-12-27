import CombUnipotent.Analysis.PositiveExponent
import CombUnipotent.Analysis.SphericalRootsExtension
import CombUnipotent.Analysis.RadialPolynomialGeometry

/-! # Polynomial geometry in every noncompact direction of a native classical group -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie.Noncompact
open ClassicalSpace RootDensity Module MvPolynomial
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (A : ClassicalSpace V)

abbrev Index := Fin (finrank ℝ (noncompact A))

def tangent : (Index A → ℝ) ≃ₗ[ℝ] noncompact A := (finBasis ℝ (noncompact A)).equivFun.symm

def bilinear : noncompact A →ₗ[ℝ] noncompact A →ₗ[ℝ] ℝ where
  toFun X := {
    toFun := fun Y ↦ (LinearMap.trace ℂ V (X.val * Y.val)).re
    map_add' := by intros; simp [mul_add]
    map_smul' := by intros; simp [LinearMap.map_smul_of_tower] }
  map_add' X Y := by ext Z; simp [add_mul]
  map_smul' c X := by ext Z; simp [LinearMap.map_smul_of_tower]

def polynomial : MvPolynomial (Index A) ℝ :=
  ∑ i, ∑ j, X i * X j * C (bilinear A (finBasis ℝ (noncompact A) i) (finBasis ℝ (noncompact A) j))

theorem evaluation (z : Index A → ℝ) :
    eval z (polynomial A) =
      (LinearMap.trace ℂ V ((tangent A z).val * (tangent A z).val)).re := by
  change _ = bilinear A (tangent A z) (tangent A z)
  have h : tangent A z = ∑ i, z i • finBasis ℝ (noncompact A) i :=
    Module.Basis.equivFun_symm_apply _ _
  rw [h]
  simp only [polynomial,map_sum,map_mul,eval_X,eval_C,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

end BMSZ.Analysis.Polar.Lie.Noncompact

namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Polar.Lie Polar.Lie.Noncompact RootDensity MvPolynomial
variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {A : ClassicalSpace V} {M : A.MatrixModel H} {a : Signature}
  (D : Extension G M a)

def axis : Coord a.rank →ₗ[ℝ] noncompact A :=
  (gen D.matched.seed).codRestrict (noncompact A) fun t ↦
    ⟨gen_real D.matched.seed t,gen_theta D.matched.seed t⟩

/-- The exponential can be any lift of the classical exponential on the whole
noncompact tangent space. Radial functions do not see this choice. -/
def geometryOf (e : noncompact A → G)
    (he : ∀ X, D.cover.proj (e X) = Noncompact.exponential M X) :
    RadialPolynomial.Geometry D.coord (Noncompact.Index A) where
  exp z := e (tangent A z)
  incl := (tangent A).symm.toLinearMap.comp D.axis
  radial g := by
    change M.coord a D.matched.fits (D.cover.proj
      (e (tangent A ((tangent A).symm (D.axis (D.coord g)))))) = _
    rw [LinearEquiv.apply_symm_apply,he]
    rw [show Noncompact.exponential M (D.axis (D.coord g)) =
      D.matched.seed.radial M (D.coord g) from Noncompact.axis M _ _]
    have ho := M.coord_ordered a D.matched.fits (D.cover.proj g)
    exact D.matched.seed.coord M D.matched.fits ho.1 ho.2
  square := C (2 * a.copies : ℝ)⁻¹ * polynomial A
  trace z := by
    have hn : (2 * a.copies : ℝ) ≠ 0 := by
      rcases a.copies_cases with h|h <;> rw [h] <;> norm_num
    rw [map_mul,eval_C,evaluation,Noncompact.trace M _ D.matched.fits,inv_mul_cancel_left₀ hn]
    simp only [coord,Function.comp_apply,he]

def geometry : RadialPolynomial.Geometry D.coord (Noncompact.Index A) :=
  D.geometryOf (fun X ↦ (D.cover.onto (Noncompact.exponential M X)).choose)
    fun X ↦ (D.cover.onto (Noncompact.exponential M X)).choose_spec

theorem polynomial_iff (e : noncompact A → G)
    (he : ∀ X, D.cover.proj (e X) = Noncompact.exponential M X)
    {f : G → ℝ} (hr : RadialPolynomial.Radial D.coord f) :
    RadialPolynomial.PolynomialOn D.geometry f ↔
      RadialPolynomial.PolynomialOn (D.geometryOf e he) f := by
  have h (z : Noncompact.Index A → ℝ) :
      f (D.geometry.exp z) = f ((D.geometryOf e he).exp z) := by
    apply hr
    change M.coord a D.matched.fits (D.cover.proj
      (D.cover.onto (Noncompact.exponential M (tangent A z))).choose) =
      M.coord a D.matched.fits (D.cover.proj (e (tangent A z)))
    rw [he,(D.cover.onto _).choose_spec]
  simp only [RadialPolynomial.PolynomialOn,h]

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
