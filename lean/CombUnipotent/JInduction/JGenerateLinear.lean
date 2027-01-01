import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A left inverse on the full linear range gives a simultaneous linear factor. -/
theorem post_linear_section (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (B : Representation ℂ G Z) (j : B.IntertwiningMap P) (hj : Function.Injective j) (h : ∀ x, f x ∈ j.range) : ∃ a : U →ₗ[ℂ] Z, ∀ x, j (a x) = f x := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective j.toLinearMap
    (LinearMap.ker_eq_bot.mpr hj)
  refine ⟨r.comp f.toLinearMap, fun x => ?_⟩
  obtain ⟨z, hz⟩ := (IntertwiningMap.mem_range B P j (f x)).mp (h x)
  have hz' : j.toLinearMap z = f.toLinearMap x := hz
  have hleft : r (j.toLinearMap z) = z := by
    calc
      r (j.toLinearMap z) = (r.comp j.toLinearMap) z := rfl
      _ = (LinearMap.id : Z →ₗ[ℂ] Z) z :=
        congrArg (fun q : Z →ₗ[ℂ] Z => q z) hr
      _ = z := rfl
  change j.toLinearMap (r (f.toLinearMap x)) = f.toLinearMap x
  calc
    j.toLinearMap (r (f.toLinearMap x)) =
        j.toLinearMap (r (j.toLinearMap z)) :=
      congrArg (fun t => j.toLinearMap (r t)) hz'.symm
    _ = j.toLinearMap z := congrArg (fun t => j.toLinearMap t) hleft
    _ = f.toLinearMap x := hz'

end BMSZ.Counting.JInduction
