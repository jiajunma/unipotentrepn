import CombUnipotent.Annihilator.DufloWitness
import CombUnipotent.Theory.MixedBoundGrowthSteps

/-! # Primitive ideals of finite codimension
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory
open scoped Classical

variable {U : Type} [Ring U] [Algebra ℂ U]

/-- A cyclic simple witness is a quotient of the enveloping algebra modulo its
two-sided annihilator, as a complex vector space. -/
theorem finite_of_ann_quotient {M : Fibre U} (hs : M.Simple)
    (hf : FiniteDimensional ℂ (U ⧸ MixedBound.space M.ann)) :
    FiniteDimensional ℂ M.V := by
  letI := hs.1
  obtain ⟨v, hv⟩ := exists_ne (0 : M.V)
  have hk : MixedBound.space M.ann ≤ LinearMap.ker (PBW.onVector M v) := by
    intro u hu
    exact Annihilator.mem.mp (show u ∈ M.ann from hu) v
  let p := (MixedBound.space M.ann).liftQ (PBW.onVector M v) hk
  apply Module.Finite.of_surjective p
  intro x
  obtain ⟨u, hu⟩ := PBW.generates hs hv x
  exact ⟨Submodule.Quotient.mk u, hu⟩

namespace Standards
variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

/-- Duflo at all parameters for primitive ideals of finite complex codimension. -/
theorem duflo_finite_quotient (c : Central R) {ν : B.Weight} {J : TwoSidedIdeal D.U}
    (h : PrimitiveAt (c.χ ν) J) (hf : FiniteDimensional ℂ (D.U ⧸ MixedBound.space J)) :
    ∃ w : R.weyl, (Y.obj (Z.label (w.val ν))).ann = J := by
  obtain ⟨hover, M, hs, rfl⟩ := h
  letI := finite_of_ann_quotient hs hf
  exact Z.ideal_of_finite_simple c hs hover

end Standards

end BMSZ.Counting.Continuation.AV
