import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JRightFirstNonzero

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- A linear operator family on the ambient space detects a row on the subrepresentation quotient. -/
theorem right_row_ambient (H : Subgroup G) (A : Representation ℂ H Y) (V : Subrepresentation A) (N : Subrepresentation V.toRepresentation) (S : Representation ℂ G X) (M : Y →ₗ[ℂ] Module.End ℂ X) (hm : ∀ (g : H) (y : V.toSubmodule) (x : X), M (A g y.val) x = M y.val (S g.val⁻¹ x)) (hz : ∀ y ∈ N.toSubmodule, M y.val = 0) (hn : ∃ y ∈ V.toSubmodule, M y ≠ 0) : ∃ q : Representation.IntertwiningMap N.quotient (S.dual.comp H.subtype), q ≠ 0 := by
  have hm' : ∀ (g : H) (y : V.toSubmodule) (x : X),
      (M.comp V.toSubmodule.subtype) (V.toRepresentation g y) x =
        (M.comp V.toSubmodule.subtype) y ((S.comp H.subtype) g⁻¹ x) := by
    intro g y x
    change M (A g y.val) x = M y.val (S g.val⁻¹ x)
    exact hm g y x
  have hz' : ∀ y ∈ N.toSubmodule,
      (M.comp V.toSubmodule.subtype) y = 0 := by
    intro y hy
    change M y.val = 0
    exact hz y hy
  have hn' : ∃ y : V.toSubmodule,
      (M.comp V.toSubmodule.subtype) y ≠ 0 := by
    obtain ⟨y, hy, h⟩ := hn
    refine ⟨⟨y, hy⟩, ?_⟩
    change M y ≠ 0
    exact h
  have hmain := right_row_nonzero (G := H) (X := X) (Y := V.toSubmodule)
    V.toRepresentation N (S.comp H.subtype : Representation ℂ H X)
    (M.comp V.toSubmodule.subtype) hm' hz' hn'
  have hd : Representation.dual (S.comp H.subtype : Representation ℂ H X) =
      (S.dual.comp H.subtype : Representation ℂ H (Module.Dual ℂ X)) := by
    ext g f x
    change f (S g.val⁻¹ x) = f (S g.val⁻¹ x)
    rfl
  rw [hd] at hmain
  exact hmain

end BMSZ.Counting.JInduction
