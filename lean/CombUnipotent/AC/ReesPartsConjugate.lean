import CombUnipotent.Analysis.IntegralCycleFamilyRanks

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {V X Y D I : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [Fintype I] {P : Paths V D I}
  {t : D → X →L[ℂ] X} {r : D → Y →L[ℂ] Y}

/-- A continuous linear equivalence transports all line derivatives and their coordinate actions. -/
theorem equiv_differential (A : Differential P t) (e : X ≃L[ℂ] Y) (he : ∀ g x, e (t g x) = r g (e x)) : ∃ B : Differential P r, ∀ a x, e (A.act a x) = B.act a (e x) := by
  classical
  let S : I → Module.End ℂ Y := fun i =>
    e.toLinearEquiv.toLinearMap.comp
      ((A.atLine i).comp e.symm.toLinearEquiv.toLinearMap)
  have hS (i : I) (x : X) : S i (e x) = e (A.atLine i x) := by
    change e (A.atLine i (e.symm (e x))) = e (A.atLine i x)
    rw [e.symm_apply_apply]
  let B : Differential P r :=
    { atLine := S
      deriv := by
        intro i y L
        rcases e.surjective y with ⟨x, rfl⟩
        change HasDerivAt (fun u : ℝ ↦ L (r (P.line i u) (e x)))
          (L (S i (e x))) 0
        have h := A.deriv i x (L.comp e.toContinuousLinearMap)
        change HasDerivAt (fun u : ℝ ↦ L (e (t (P.line i u) x)))
          (L (e (A.atLine i x))) 0 at h
        rw [hS i x]
        simpa only [he] using h }
  refine ⟨B, ?_⟩
  intro a x
  rw [A.act_apply a x, B.act_apply a (e x)]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun z : Y ↦ P.coeff a i • z) (hS i x).symm

end BMSZ.Theory.LeviExtension
