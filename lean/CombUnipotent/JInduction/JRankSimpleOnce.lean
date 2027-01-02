import CombUnipotent.JInduction.JRankSimple
import CombUnipotent.JInduction.JRankOnce
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A rank-one algebra operator singles out one simple constituent with multiplicity one. -/
theorem rank_column_simple_once [FiniteDimensional ℂ V] [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) : (rankColumn P v).toRepresentation.IsIrreducible ∧ finrank ℂ ((rankColumn P v).toRepresentation.IntertwiningMap P) = 1 := by
  exact ⟨rank_column_simple P v ℓ hv hl c hc, rank_column_once P v ℓ hv hl c hc⟩

end BMSZ.Counting.JInduction
