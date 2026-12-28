import CombUnipotent.Theory.MixedParameterPlaneImage

/-! # Transitivity of the defining compact group on the real isotropic plane -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Topology MeasureTheory
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact

open scoped InnerProductSpace

namespace Plane
variable {A : ClassicalGroup} {D : Type} [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {T : A.G →* (D →L[ℝ] D)} (C : MatrixCoordinates A T)
  (h : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re)
  {P : Submodule ℂ A.V} (hp : Isotropic A.space P)

theorem lift_isometry (r : D ≃ₗᵢ[ℝ] D)
    (h₁ : ∀ i x, r (C.ops h i x) = C.ops h i (r x))
    (h₂ : ∀ x, r ((C.space h).R x) = (C.space h).R (r x)) :
    ∃ k : A.native.K, ∀ x, T k.val x = r x := by
  obtain ⟨g,hg⟩ := C.full (C.forms h) r.toLinearEquiv h₁ (fun x y ↦ by
    change ⟪(C.space h).R (r y),r x⟫_ℝ = ⟪(C.space h).R y,x⟫_ℝ
    rw [← h₂,r.inner_map_map])
  have hk : g ∈ A.native.K := by
    apply (C.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) h g).mpr
    intro x y
    rw [hg,hg]
    exact r.inner_map_map x y
  exact ⟨⟨g,hk⟩,hg⟩

include h hp in
theorem move (g : A.G) :
    ∃ k : A.native.K, ∀ x : image C P, ∃ y : image C P, T k.val x.val = T g y.val := by
  let L := (image C P).subtypeₗᵢ
  let B := (T g).toLinearMap.comp L.toLinearMap
  have act : ∀ i x, L (op C h hp i x) = C.ops h i (L x) := fun _ _ ↦ rfl
  have moved : ∀ i x, B (op C h hp i x) = C.ops h i (B x) := by
    intro i x
    exact C.commute h i g _
  have e (x : image C P) : T g⁻¹ (B x) = x.val := by
    change T g⁻¹ (T g x.val) = x.val
    rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,← map_mul,
      inv_mul_cancel,map_one]
    rfl
  have inj : Function.Injective B :=
    fun x y he ↦ Subtype.ext ((e x).symm.trans ((congrArg (T g⁻¹) he).trans (e y)))
  have zero (x y : image C P) : (C.space h).form (B x) (B y) = 0 :=
    (C.preserve h g _ _).trans (null C h hp x y)
  obtain ⟨r,hr,hi,he⟩ := CompactFlags.take_arbitrary (C.space h) (C.rotate_metric h)
    L (null C h hp) act moved inj zero
  obtain ⟨k,hk⟩ := lift_isometry C h r hi he
  refine ⟨k,fun x ↦ ?_⟩
  rw [hk]
  exact hr x

end Plane

end Flag
end BMSZ.Theory.MixedParameter
