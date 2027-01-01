import CombUnipotent.CountingProof.HOneCosSystem
import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z V : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup V] [Module ℂ V]

/-- The composite is fixed under conjugation by the subgroup. -/
theorem subgroup_projection_fixed (φ : H →* G) (S : Representation ℂ G Z) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (q : Representation.IntertwiningMap (S.comp φ) A) (h : H) : linHom S S (φ h) (a.toLinearMap.comp q.toLinearMap) = (a.toLinearMap.comp q.toLinearMap) := by
  classical
  let F : Z →ₗ[ℂ] Z := a.toLinearMap.comp q.toLinearMap
  have hcomm : ∀ v : Z, F (S (φ h) v) = S (φ h) (F v) := by
    intro v
    have hq : q.toLinearMap (S (φ h) v) = A h (q.toLinearMap v) := by
      exact IntertwiningMap.isIntertwining (S.comp φ) A q h v
    have ha : a.toLinearMap (A h (q.toLinearMap v)) =
        S (φ h) (a.toLinearMap (q.toLinearMap v)) := by
      exact IntertwiningMap.isIntertwining A (S.comp φ) a h (q.toLinearMap v)
    calc
      F (S (φ h) v) = a.toLinearMap (q.toLinearMap (S (φ h) v)) := rfl
      _ = a.toLinearMap (A h (q.toLinearMap v)) := by rw [hq]
      _ = S (φ h) (a.toLinearMap (q.toLinearMap v)) := ha
      _ = S (φ h) (F v) := rfl
  have hmul : S (φ h) * S ((φ h)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  apply LinearMap.ext
  intro z
  have hc : S (φ h) (S ((φ h)⁻¹) z) = z := by
    have hcomp := congrArg (fun L : Module.End ℂ Z => L z) hmul
    exact hcomp
  change S (φ h) (F (S ((φ h)⁻¹) z)) = F z
  calc
    S (φ h) (F (S ((φ h)⁻¹) z)) =
        F (S (φ h) (S ((φ h)⁻¹) z)) := (hcomm _).symm
    _ = F z := by rw [hc]

end BMSZ.Counting.JInduction
