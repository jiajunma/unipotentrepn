import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JRankIncludeNe
import CombUnipotent.JInduction.JRankScalar
import CombUnipotent.JInduction.JRankProject
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The column has ambient multiplicity one. -/
theorem rank_column_once [FiniteDimensional ℂ V] [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) : finrank ℂ ((rankColumn P v).toRepresentation.IntertwiningMap P) = 1 := by
  obtain ⟨z, hz⟩ := rank_column_project P v ℓ hv hl c hc
  let F : ((rankColumn P v).toRepresentation.IntertwiningMap P) →ₗ[ℂ] ℂ :=
    { toFun := fun L => ℓ (L z)
      map_add' := by
        intro L M
        change ℓ (L z + M z) = ℓ (L z) + ℓ (M z)
        exact map_add ℓ (L z) (M z)
      map_smul' := by
        intro a L
        change ℓ (a • L z) = a • ℓ (L z)
        exact map_smul ℓ a (L z) }
  have hcoord : ∀ (L : (rankColumn P v).toRepresentation.IntertwiningMap P)
      (y : (rankColumn P v).toSubmodule), L y = F L • y.val := by
    intro L y
    obtain ⟨t, ht⟩ := rank_column_scalar P v ℓ hv hl c hc L
    have hFL : F L = t := by
      change ℓ (L z) = t
      rw [ht z, map_smul, hz, smul_eq_mul, mul_one]
    rw [hFL]
    exact ht y
  have hF_inj : Function.Injective F := by
    intro L M h
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro y
    change L y = M y
    rw [hcoord L y, hcoord M y, h]
  have hF_surj : Function.Surjective F := by
    intro b
    obtain ⟨i, hi⟩ := generated_inclusion_exists P (rankColumn P v)
    refine ⟨b • i, ?_⟩
    change ℓ (b • i z) = b
    rw [hi z, map_smul, hz, smul_eq_mul, mul_one]
  have hF : Function.Bijective F := ⟨hF_inj, hF_surj⟩
  rw [(LinearEquiv.ofBijective F hF).finrank_eq]
  exact Module.finrank_self ℂ

end BMSZ.Counting.JInduction
