import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathKill
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A projection onto the selected column kills all other summands. -/
theorem rank_off_diagonal [Finite G] (P : Representation ℂ G V) (v : I → V) (f : I → V →ₗ[ℂ] ℂ) (c : I → MonoidAlgebra ℂ G) (hv : ∀ i, v i ≠ 0) (hf : ∀ i, f i ≠ 0) (hc : ∀ i x, P.asAlgebraHom (c i) x = f i x • v i) (F : Finset I) (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → rankColumn P (v i) ≠ rankColumn P (v j)) (x : I → V) (hx : ∀ i ∈ F, x i ∈ rankColumn P (v i)) (k : I) (hk : k ∈ F) (R : P.IntertwiningMap P) (hR : ∀ z, R z ∈ rankColumn P (v k)) (eR : ∀ z ∈ rankColumn P (v k), R z = z) : ∀ j ∈ F, j ≠ k → R (x j) = 0 := by
  intro j hj hne
  exact rank_projection_kills P (v k) (f k) (hv k) (hf k) (c k) (hc k)
    (v j) (f j) (hv j) (hf j) (c j) (hc j) R hR
    (hsep k hk j hj (Ne.symm hne)) (x j) (hx j hj)

end BMSZ.Counting.JInduction
