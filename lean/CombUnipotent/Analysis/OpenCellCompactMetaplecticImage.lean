import CombUnipotent.Analysis.OpenCellCompactMetaplecticBlock

/-! # Realization of the middle block in the native matrix group -/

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
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativeMiddle
variable {C C'} (p : NativeMiddle C C')

open ClassicalSpace OrthogonalSum

theorem preserve (g x y) : C'.realForm (p.block g x) (p.block g y) = C'.realForm x y := by
  change C'.realForm (p.operator g x) (p.operator g y) = _
  obtain ⟨u,v,hv,rfl⟩ := p.orthogonal x
  obtain ⟨w,z,hz,rfl⟩ := p.orthogonal y
  have h (u) : ⟪C'.rotate z,p.j u⟫_ℝ = 0 := by
    rw [C'.flip p.metric₂,p.middle,real_inner_comm,hz,mul_zero]
  have h' (w) : ⟪C'.rotate (p.j w),v⟫_ℝ = 0 := by
    rw [p.middle,real_inner_comm,hv]
  rw [map_add,p.operator_j,p.operator_fixed _ _ hv,map_add,p.operator_j,p.operator_fixed _ _ hz]
  have he (u w) : C'.realForm (p.j u + v) (p.j w + z) =
      C.realForm u w + C'.realForm v z := by
    rw [← p.pair]
    simp only [MatrixCoordinates.realForm,map_add,inner_add_left,inner_add_right,h,h',add_zero,zero_add]
  rw [he,he,C.preserve p.metric₁]

theorem realized (g) : ∃ u, p.Acts g u := by
  have hi : Function.Bijective (p.block g) := by
    have h (g) : Function.LeftInverse (p.block g⁻¹) (p.block g) := by
      intro x
      change (p.block g⁻¹ * p.block g) x = x
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    refine ⟨(h g).injective,fun x ↦ ⟨p.block g⁻¹ x,?_⟩⟩
    simpa only [inv_inv] using h g⁻¹ x
  let e := LinearEquiv.ofBijective (p.block g).toLinearMap hi
  obtain ⟨u,hu⟩ := C'.full (C'.forms p.metric₂) e (p.commute g) (p.preserve g)
  exact ⟨u,p.acts_iff.mpr (ContinuousLinearMap.ext hu)⟩

omit [FiniteDimensional ℝ D'] in
theorem projection_eq (C' : MatrixCoordinates U B₀) (u v : U.G) : U.native.cover.proj u = U.native.cover.proj v ↔ B₀ u = B₀ v := by
  rw [C'.same]
  exact U.matrix.rep.injective.eq_iff.symm

theorem exists_projection :
    ∃ f : A.G →* U.H, ∀ g u, U.native.cover.proj u = f g ↔ p.Acts g u := by
  choose w hw using p.realized
  have h (g) : B₀ (w g) = p.block g := p.acts_iff.mp (hw g)
  let f : A.G →* U.H :=
    { toFun g := U.native.cover.proj (w g)
      map_one' := by
        rw [← map_one U.native.cover.proj,projection_eq C',h,map_one,map_one]
      map_mul' g g' := by
        rw [← map_mul,projection_eq C',h,map_mul,map_mul,h,h] }
  refine ⟨f,fun g u ↦ ?_⟩
  change _ = U.native.cover.proj (w g) ↔ _
  rw [projection_eq C',h,p.acts_iff]
  rfl

end NativeMiddle
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
