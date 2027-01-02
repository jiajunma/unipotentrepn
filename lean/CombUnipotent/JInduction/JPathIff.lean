import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathNonzero
import CombUnipotent.JInduction.JRankTest
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Existence of a nonzero sandwich characterizes equality of actual column spaces. -/
theorem rank_sandwich_iff [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (m : V →ₗ[ℂ] ℂ) (hw : w ≠ 0) (hm : m ≠ 0) (d : MonoidAlgebra ℂ G) (hd : ∀ x, P.asAlgebraHom d x = m x • w) : rankColumn P v = rankColumn P w ↔ ∃ h : G, P.asAlgebraHom (c * MonoidAlgebra.single h 1 * d) ≠ 0 := by
  rw [rank_column_test P v ℓ hv hl c hc w m hw hm d hd]
  exact exists_congr fun h => (rank_sandwich_nonzero P v ℓ hv c hc w m hm d hd h).symm

end BMSZ.Counting.JInduction
