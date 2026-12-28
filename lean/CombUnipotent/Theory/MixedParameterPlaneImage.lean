import CombUnipotent.Theory.MixedParameterTopology
import CombUnipotent.Analysis.OpenCellCompactWittClassicalCoordinates
import CombUnipotent.Analysis.OpenCellCompactFrameCoordinates
import CombUnipotent.Analysis.OpenCellCompactCoordinatesContinuous
import CombUnipotent.Analysis.OpenCellCompactArbitraryTransport

/-! # The real isotropic subspace in the defining Euclidean coordinates -/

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

def image (P : Submodule ℂ A.V) : Submodule ℝ D :=
  (P.restrictScalars ℝ).map C.e.toLinearMap

omit [FiniteDimensional ℝ D] in
theorem mem (x : A.V) : C.e x ∈ image C P ↔ x ∈ P := by
  exact ⟨fun ⟨_,hy,e⟩ ↦ C.e.injective e ▸ hy,fun hx ↦ ⟨x,hx,rfl⟩⟩

theorem reflect (Q : Submodule ℝ D) (f : D ≃ₗᵢ[ℝ] D) (h : ∀ x ∈ Q, f x ∈ Q) :
    ∀ x, f x ∈ Q → x ∈ Q := by
  let F : Q →ₗ[ℝ] Q := (f.toLinearEquiv.toLinearMap.comp Q.subtype).codRestrict Q
    (fun x ↦ h x x.prop)
  have inj : Function.Injective F :=
    fun _ _ e ↦ Subtype.ext (f.injective (congrArg Subtype.val e))
  intro x hx
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp inj ⟨f x,hx⟩
  exact (show y.val = x from f.injective (congrArg Subtype.val hy)) ▸ y.prop

include hp

theorem basic (i : Bool) : ∀ v ∈ image C P, C.axis h i v ∈ image C P := by
  rintro _ ⟨x,hx,rfl⟩
  change C.ops h (i,false) (C.e x) ∈ image C P
  cases i
  · rw [C.ops_false,mem]
    exact P.smul_mem _ hx
  rw [C.ops_true,mem]
  exact hp.real _ hx

theorem stable (i : Bool × Bool) : ∀ v ∈ image C P, C.ops h i v ∈ image C P := by
  rintro v hv
  rcases i with ⟨i,_|_⟩
  · exact basic C h hp i v hv
  change (C.axis h i).symm v ∈ image C P
  apply reflect _ _ (basic C h hp i)
  rwa [LinearIsometryEquiv.apply_symm_apply]

def op (i : Bool × Bool) : image C P →ₗ[ℝ] image C P :=
  (C.ops h i).restrict (fun x hx ↦ stable C h hp i x hx)

theorem null (x y : image C P) : (C.space h).form x.val y.val = 0 := by
  obtain ⟨x,hx,ex⟩ := x.prop
  obtain ⟨y,hy,ey⟩ := y.prop
  rw [← ex,← ey]
  change C.realForm (C.e x) (C.e y) = 0
  rw [C.realForm_apply h,hp.null _ hx _ (hp.real _ hy),Complex.zero_re]

end Plane

end Flag
end BMSZ.Theory.MixedParameter
