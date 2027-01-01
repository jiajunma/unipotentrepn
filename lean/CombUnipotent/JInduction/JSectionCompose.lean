import CombUnipotent.JInduction.Passage

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H C U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Restricting a retraction along any postcomposition factor. -/
theorem retraction_after_post (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (S : Representation ℂ G Z) (f : A.IntertwiningMap (P.comp φ)) (i : S.IntertwiningMap P) (a : A.IntertwiningMap (S.comp φ)) (h : post φ A i a = f) (q : Representation.IntertwiningMap (P.comp φ) A) (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id) : (q.comp (restrictMap φ i)).toLinearMap.comp a.toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro u
  have hu := congrArg (fun g : A.IntertwiningMap (P.comp φ) => g u) h
  change i (a u) = f u at hu
  change q (i (a u)) = u
  rw [hu]
  exact LinearMap.congr_fun hq u

end BMSZ.Counting.JInduction
