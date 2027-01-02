import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathVanish
import CombUnipotent.JInduction.JPathLive
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A sandwich acts nontrivially exactly when its scalar is nonzero. -/
theorem rank_sandwich_nonzero (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (m : V →ₗ[ℂ] ℂ) (hm : m ≠ 0) (d : MonoidAlgebra ℂ G) (hd : ∀ x, P.asAlgebraHom d x = m x • w) (h : G) : P.asAlgebraHom (c * MonoidAlgebra.single h 1 * d) ≠ 0 ↔ ℓ (P h w) ≠ 0 := by
  constructor
  · intro hne he
    exact hne (rank_sandwich_vanish P v ℓ c hc w m d hd h he)
  · intro he
    exact rank_sandwich_live P v ℓ hv c hc w m hm d hd h he

end BMSZ.Counting.JInduction
