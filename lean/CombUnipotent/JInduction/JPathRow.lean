import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JRankTest
import CombUnipotent.JInduction.JRankDetect
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Keeping the row line keeps the actual column space. -/
theorem rank_row_line [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (m : V →ₗ[ℂ] ℂ) (hw : w ≠ 0) (hm : m ≠ 0) (d : MonoidAlgebra ℂ G) (hd : ∀ x, P.asAlgebraHom d x = m x • w) (hk : ∃ t : ℂ, m = t • ℓ) : rankColumn P v = rankColumn P w := by
  obtain ⟨t, ht⟩ := hk
  obtain ⟨h, hh⟩ := rank_column_detect P w m hw hm d hd w rfl
  apply (rank_column_test P v ℓ hv hl c hc w m hw hm d hd).mpr
  refine ⟨h, ?_⟩
  intro hzero
  apply hh
  rw [ht, LinearMap.smul_apply, hzero, smul_zero]

end BMSZ.Counting.JInduction
