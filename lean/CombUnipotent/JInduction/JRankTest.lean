import CombUnipotent.JInduction.JRankDetect
import CombUnipotent.JInduction.JRankEquality
import CombUnipotent.JInduction.JRankContain
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Equality of two actual column spaces is detected by one nonzero row evaluation. -/
theorem rank_column_test [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (m : V →ₗ[ℂ] ℂ) (hw : w ≠ 0) (hm : m ≠ 0) (d : MonoidAlgebra ℂ G) (hd : ∀ x, P.asAlgebraHom d x = m x • w) : rankColumn P v = rankColumn P w ↔ ∃ h : G, ℓ (P h w) ≠ 0 := by
  constructor
  · intro e
    exact rank_column_detect P v ℓ hv hl c hc w e
  · intro ht
    exact rank_column_equality P w m hw hm d hd v hv
      (rank_column_contain P v ℓ c hc w ht)

end BMSZ.Counting.JInduction
