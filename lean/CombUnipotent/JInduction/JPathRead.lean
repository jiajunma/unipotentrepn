import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathOff
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- An equivariant projection reads its summand in a finite sum. -/
theorem rank_read_summand [Finite G] (P : Representation ℂ G V) (v : I → V) (f : I → V →ₗ[ℂ] ℂ) (c : I → MonoidAlgebra ℂ G) (hv : ∀ i, v i ≠ 0) (hf : ∀ i, f i ≠ 0) (hc : ∀ i x, P.asAlgebraHom (c i) x = f i x • v i) (F : Finset I) (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → rankColumn P (v i) ≠ rankColumn P (v j)) (x : I → V) (hx : ∀ i ∈ F, x i ∈ rankColumn P (v i)) (k : I) (hk : k ∈ F) (R : P.IntertwiningMap P) (hR : ∀ z, R z ∈ rankColumn P (v k)) (eR : ∀ z ∈ rankColumn P (v k), R z = z) : R (∑ i ∈ F, x i) = x k := by
  rw [map_sum]
  rw [Finset.sum_eq_single k]
  · exact eR (x k) (hx k hk)
  · intro j hj hjk
    exact rank_off_diagonal P v f c hv hf hc F hsep x hx k hk R hR eR j hj hjk
  · intro h
    exact (h hk).elim

end BMSZ.Counting.JInduction
