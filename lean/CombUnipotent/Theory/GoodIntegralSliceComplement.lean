import CombUnipotent.Theory.GoodIntegralSliceCharacter

/-! # Euclidean coordinates transverse to the stabilizer tangent -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  {T V : Submodule ℝ R}

/-- Retain the given inclusion on the first factor, even if the
complement has dimension zero. -/
theorem complement (h : T ≤ V) :
    ∃ n : ℕ, ∃ e : (↥T × Coordinates n) ≃L[ℝ] ↥V,
      ∀ t : T, (e (t,0)).val = t.val := by
  let f := Submodule.inclusion h
  have hi : Function.Injective f := fun _ _ he ↦ Subtype.ext (congrArg (fun x : V ↦ x.val) he)
  let A := LinearMap.range f
  obtain ⟨Z,hZ⟩ := A.exists_isCompl
  let e : ↥T ≃L[ℝ] ↥A := (LinearEquiv.ofInjective f hi).toContinuousLinearEquiv
  let v : Coordinates (Module.finrank ℝ Z) ≃L[ℝ] ↥Z :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let r := (A.prodEquivOfIsCompl Z hZ).toContinuousLinearEquiv
  refine ⟨_,(e.prodCongr v).trans r,fun t ↦ ?_⟩
  change ((e t).val + (v 0).val).val = _
  rw [map_zero,Submodule.coe_zero,add_zero]
  rfl

end Slice

end BMSZ.Theory.GoodIntegral.Directional
