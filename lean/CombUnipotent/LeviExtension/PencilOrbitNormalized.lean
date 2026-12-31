import CombUnipotent.LeviExtension.PencilOrbitGrading
import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # Polynomial correction turns l into the required simultaneous isometry -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {X Y : End ℂ V} (l : V ≃ₗ[ℂ] V)

/-- Polynomial correction turns l into the required simultaneous isometry. -/
theorem pencil_orbit_normalized (hx : X ∈ Q.p) (hy : Y ∈ Q.p)
    (hl : ∀ v, Y (l v) = l (X v)) (hs : ∀ v, Q.S (l v) = l (Q.S v)) :
    ∃ i : V ≃ₗ[ℂ] V, (∀ v, Y (i v) = i (X v)) ∧
      (∀ v, Q.S (i v) = i (Q.S v)) ∧ ∀ v w, Q.B (i v) (i w) = Q.B v w := by
  have hS := pencil_orbit_grading l hs
  have hε : Q.ε = Q.ε := rfl
  obtain ⟨p, hp, _⟩ := ClassicalSpace.PolarOrbit.root_fixes (ratio_injective Q Q l)
  let u := correction hp
  have hu (v : V) : X (u v) = u (X v) :=
    SquareRoot.eval_commute (ratio_commute hx.1 hy.1 hl) p v
  have hU (v : V) : Q.S (u v) = u (Q.S v) :=
    SquareRoot.eval_commute hS p v
  refine ⟨u.symm.trans l, fun v ↦ ?_, fun v ↦ ?_, fun v w ↦ ?_⟩
  · change Y (l (u.symm v)) = l (u.symm (X v))
    rw [hl, inverse_commute u hu]
  · change Q.S (l (u.symm v)) = l (u.symm (Q.S v))
    rw [hs, inverse_commute u hU]
  · change Q.B (l (u.symm v)) (l (u.symm w)) = Q.B v w
    rw [← correction_apply hε hp]
    change Q.B (u (u.symm v)) (u (u.symm w)) = _
    rw [u.apply_symm_apply, u.apply_symm_apply]

end BMSZ.Theory.LeviExtension.Effective
