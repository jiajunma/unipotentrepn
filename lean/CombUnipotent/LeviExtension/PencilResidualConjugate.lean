import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # A complex-K isometry postcomposes a frame while preserving its conjugated X -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ}
    {A : StringFamily Q l} {T : End ℂ V} {D : ILS} {κ : Kind}

/-- A complex-K isometry postcomposes a frame while preserving its conjugated X. -/
theorem pencil_residual_conjugate (H : Frame A) (i : V ≃ₗ[ℂ] V) (hi : i ∈ Q.complexK) :
    ∃ H' : Frame A, H'.X = i.conj H.X := by
  obtain ⟨hiB, hiS⟩ := Q.mem_complexK.mp hi
  let H' : Frame A :=
    { e := H.e.trans i
      grade := fun v => by
        change Q.S (i (H.e v)) = i (H.e (grading A v))
        rw [hiS]
        exact congrArg i (H.grade v)
      form := fun v w => by
        change Q.B (i (H.e v)) (i (H.e w)) = A.family.space.B v w
        rw [hiB]
        exact H.form v w }
  refine ⟨H', ?_⟩
  apply LinearMap.ext
  intro t
  rfl

end BMSZ.Theory.LeviExtension.Effective
