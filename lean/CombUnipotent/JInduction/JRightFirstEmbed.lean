import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JDualSimple
import CombUnipotent.JInduction.JDualInject
import CombUnipotent.JInduction.JRightFirstSection
import CombUnipotent.JInduction.JRightFirstOriginal

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- A full subgroup row for a self-dual simple type yields an embedding into the quotient. -/
theorem right_row_embedding [Finite G] [FiniteDimensional ℂ X] (H : Subgroup G) (hH : H = ⊤) (S : Representation ℂ G X) (hs : S.IsIrreducible) (hp : Nonempty (Representation.Equiv S.dual S)) (B : Representation ℂ H Y) (hq : ∃ q : B.IntertwiningMap (S.dual.comp H.subtype), q ≠ 0) : ∃ i : Representation.IntertwiningMap (S.comp H.subtype) B, i ≠ 0 ∧ Function.Injective i := by
  obtain ⟨q, hq⟩ := hq
  obtain ⟨j, hj, _⟩ := right_row_section H hH S.dual (right_dual_simple S hs) B q hq
  obtain ⟨p⟩ := hp
  obtain ⟨i, hi⟩ := right_row_original H S B p j hj
  exact ⟨i, hi, right_dual_inject H hH S hs B i hi⟩

end BMSZ.Counting.JInduction
