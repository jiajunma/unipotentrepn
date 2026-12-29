import CombUnipotent.Annihilator.HarishChandra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! # Translation and commutators on the smooth test algebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff

theorem test_product_apply {A : SmoothGroup} (X : A.lie) (u v : A.Test) (g : A.G) :
    X (u * v) g = u g * X v g + v g * X u g := by
  rw [LeftInvariantDerivation.leibniz] <;> rfl

end BMSZ.Counting.Symmetric.Marked.Cartan
