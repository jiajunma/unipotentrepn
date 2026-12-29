import CombUnipotent.Annihilator.DufloFinite

/-! # Finite codimension of an annihilator from the action on the module
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory
open scoped Classical

theorem ann_quotient_finite {U : Type} [Ring U] [Algebra ℂ U] (M : Fibre U) [FiniteDimensional ℂ M.V] :
  FiniteDimensional ℂ (U ⧸ MixedBound.space M.ann) := by
  have h : MixedBound.space M.ann = LinearMap.ker M.d.toLinearMap := by
    ext u
    change u ∈ M.ann ↔ u ∈ LinearMap.ker M.d.toLinearMap
    rw [Annihilator.mem, LinearMap.mem_ker]
    constructor
    · intro hu
      exact LinearMap.ext hu
    · intro hu v
      exact DFunLike.congr_fun hu v
  rw [h]
  exact Module.Finite.of_injective
    (LinearMap.quotKerEquivRange M.d.toLinearMap).toLinearMap
    (LinearMap.quotKerEquivRange M.d.toLinearMap).injective

theorem finite_iff_ann_quotient {U : Type} [Ring U] [Algebra ℂ U] {M : Fibre U}
    (hs : M.Simple) :
    FiniteDimensional ℂ M.V ↔ FiniteDimensional ℂ (U ⧸ MixedBound.space M.ann) :=
  ⟨fun _ ↦ ann_quotient_finite M, finite_of_ann_quotient hs⟩

end BMSZ.Counting.Continuation.AV
