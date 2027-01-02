import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JRankScalar
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- An equivariant endomorphism of the ambient space fixing a nonzero vector in the column fixes it pointwise. -/
theorem rank_column_fix [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (R : P.IntertwiningMap P) (x : V) (hx : x ∈ rankColumn P v) (hne : x ≠ 0) (he : R x = x) : ∀ y ∈ rankColumn P v, R y = y := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (rankColumn P v)
  obtain ⟨t, ht⟩ := rank_column_scalar P v ℓ hv hl c hc (R.comp i)
  have hgeneral : ∀ y ∈ rankColumn P v, R y = t • y := by
    intro y hy
    have h := ht (⟨y, hy⟩ : (rankColumn P v).toSubmodule)
    change R (i (⟨y, hy⟩ : (rankColumn P v).toSubmodule)) = t • y at h
    rw [hi] at h
    exact h
  have htx : t • x = x := (hgeneral x hx).symm.trans he
  have ht1 : t = 1 := by
    apply smul_left_injective ℂ hne
    simpa only [one_smul] using htx
  intro y hy
  rw [hgeneral y hy, ht1, one_smul]

end BMSZ.Counting.JInduction
