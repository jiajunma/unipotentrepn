import CombUnipotent.AC.OrbitMatrices
import CombUnipotent.AC.DualUnions
import CombUnipotent.AC.FiniteTwists

/-! # Dimension and closure of the full saturation of a primitive variety -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [FiniteDimensional ℂ V]


open BMSZ.AC.Isometry Symbols DualSpace

theorem finite_varieties (J : TwoSidedIdeal (algebra Q)) :
    (Set.range fun g : Q.isometryGroup ↦
      dual g '' (enveloping (matrixLie Q)).variety J).Finite := by
  apply ((finite_conjugates Q J).image (enveloping (matrixLie Q)).variety).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨_,⟨g,rfl⟩,variety_translate g J⟩

theorem saturation_dim (J : TwoSidedIdeal (algebra Q)) :
    dim (⋃ g : Q.isometryGroup, dual g '' (enveloping (matrixLie Q)).variety J) ≤
      dim ((enveloping (matrixLie Q)).variety J) := by
  apply range_union _ (finite_varieties J)
  intro g
  exact pull (adjoint g).toLinearMap _

/-- The argument needs finiteness only for the translates of the closed
variety. The carrier of a single connected piece is contained in that variety. -/
theorem stratum {J : TwoSidedIdeal (algebra Q)} (O : (data Q).Orbit)
    (he : (enveloping (matrixLie Q)).variety J = O.variety) :
    ∃ ys : DualPart, (shape Q ys).Nonempty ∧
      (∀ g : Q.isometryGroup, dual g '' (enveloping (matrixLie Q)).variety J ⊆
        tracePoint Q '' shapeClosure Q ys) ∧
      dim (tracePoint Q '' shape Q ys) ≤ dim ((enveloping (matrixLie Q)).variety J) := by
  obtain ⟨ys,hne,hs,hc⟩ := orbit_matrices Q O
  refine ⟨ys,hne,fun g ↦ ?_,?_⟩
  · rw [he]
    exact (Set.image_mono hc).trans (closure_stable g)
  rw [hs]
  refine le_trans (dim_mono ?_) (saturation_dim J)
  rw [he]
  exact Set.iUnion_mono fun _ ↦ Set.image_mono (AV.subset_closure _)

end BMSZ.AC.ClassicalOrbit
