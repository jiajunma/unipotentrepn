import CombUnipotent.JInduction.JRankTest
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The nonvanishing test is symmetric for two rank-one operators. -/
theorem rank_column_symm [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (m : V →ₗ[ℂ] ℂ) (hw : w ≠ 0) (hm : m ≠ 0) (d : MonoidAlgebra ℂ G) (hd : ∀ x, P.asAlgebraHom d x = m x • w) : (∃ h : G, ℓ (P h w) ≠ 0) ↔ ∃ h : G, m (P h v) ≠ 0 := by
  rw [← rank_column_test P v ℓ hv hl c hc w m hw hm d hd,
    ← rank_column_test P w m hw hm d hd v ℓ hv hl c hc, eq_comm]

end BMSZ.Counting.JInduction
