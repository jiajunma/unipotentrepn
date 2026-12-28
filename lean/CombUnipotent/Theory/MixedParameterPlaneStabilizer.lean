import CombUnipotent.Theory.MixedParameterPlaneMove

/-! # Closedness and compact factorization for the actual stabilizer -/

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

omit [FiniteDimensional ℝ D] in
theorem criterion (g : A.G) :
    (∀ x, (A.native.defining.data.rep g).val x ∈ P ↔ x ∈ P) ↔
    ∀ y ∈ image C P, T g y ∈ image C P := by
  have test (x : A.V) : T g (C.e x) ∈ image C P ↔
      (A.native.defining.data.rep g).val x ∈ P := by
    rw [C.action]
    exact mem C _
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := C.e.surjective y
    exact (test x).mpr ((h x).mpr ((mem C x).mp hy))
  intro e
  let f : A.V ≃ₗ[ℂ] A.V := (A.native.defining.data.rep g).val
  have h (x) (hx : x ∈ P) : f x ∈ P :=
    (test x).mp (e _ ((mem C x).mpr hx))
  let F : P →ₗ[ℂ] P := f.toLinearMap.restrict h
  have hf : Function.Injective F :=
    fun _ _ he ↦ Subtype.ext (f.injective (congrArg Subtype.val he))
  intro x
  refine ⟨fun hx ↦ ?_,h x⟩
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hf ⟨f x,hx⟩
  exact (show y.val = x from f.injective (congrArg Subtype.val hy)) ▸ y.prop

include C in
theorem closed (P : Submodule ℂ A.V) : IsClosed
    {g : A.G | ∀ x, (A.native.defining.data.rep g).val x ∈ P ↔ x ∈ P} := by
  simp_rw [criterion C]
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun y ↦ by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ (image C P).isClosed_of_finiteDimensional.preimage
      (C.cont.clm_apply continuous_const)

include C h hp in
theorem factor (g : A.G) : ∃ k : A.native.K, ∀ x,
    (A.native.defining.data.rep (g*k.val)).val x ∈ P ↔ x ∈ P := by
  obtain ⟨k,hk⟩ := move C h hp g⁻¹
  refine ⟨k,(criterion C _).mpr ?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hk ⟨x,hx⟩
  change T k.val x = T g⁻¹ y.val at hy
  rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hy,
    ← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,← map_mul,mul_inv_cancel,map_one]
  exact y.prop

end Plane

end Flag
end BMSZ.Theory.MixedParameter
