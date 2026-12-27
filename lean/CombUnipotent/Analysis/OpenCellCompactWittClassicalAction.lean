import CombUnipotent.Analysis.OpenCellCompactWittClassicalSpace

/-! # Invariance of the explicit real form and auxiliary structures -/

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

open scoped InnerProductSpace
namespace MatrixCoordinates
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {A₀ : A.G →* (D →L[ℝ] D)} (C : MatrixCoordinates A A₀)
  (h : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re)

omit [FiniteDimensional ℝ D] in
theorem generator_action (i : Bool) (g : A.G) (x) :
    (A.native.defining.data.rep g).val (generator A i x) =
    generator A i ((A.native.defining.data.rep g).val x) := by
  cases i
  · exact map_smul _ _ _
  · exact ((A.native.defining.data.rep g).prop.2 x).symm

omit [FiniteDimensional ℝ D] in
theorem form_action (g : A.G) (x y) :
    A.space.B ((A.native.defining.data.rep g).val x)
      (A.space.J ((A.native.defining.data.rep g).val y)) = A.space.B x (A.space.J y) := by
  erw [(A.native.defining.data.rep g).prop.2,(A.native.defining.data.rep g).prop.1]
  rfl

theorem forms : C.Forms C.realForm (C.ops h) :=
  ⟨C.realForm_apply h,⟨(false,false),C.ops_false h⟩,(true,false),C.ops_true h⟩

include h in
omit [FiniteDimensional ℝ D] in
theorem preserve (g x y) : C.realForm (A₀ g x) (A₀ g y) = C.realForm x y := by
  obtain ⟨x,rfl⟩ := C.e.surjective x
  obtain ⟨y,rfl⟩ := C.e.surjective y
  erw [C.action,C.action,C.realForm_apply h,C.realForm_apply h,form_action]

theorem commute (i g x) : A₀ g (C.ops h i x) = C.ops h i (A₀ g x) := by
  refine C.ops_comm h _ (fun j y ↦ ?_) i x
  obtain ⟨y,rfl⟩ := C.e.surjective y
  erw [C.basic_apply,C.action,C.action,C.basic_apply,generator_action]

end MatrixCoordinates
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
