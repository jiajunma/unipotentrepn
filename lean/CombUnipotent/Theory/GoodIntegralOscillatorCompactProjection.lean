import CombUnipotent.Theory.GoodIntegralOscillatorFischerLemma
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Finite-dimensional orthogonal projections for the algebraic Fischer form -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]
open Module
namespace Proj
variable {S : Submodule ℂ (Poly ι)} {p q : Poly ι}

def Matches (S : Submodule ℂ (Poly ι)) (p q : Poly ι) :=
  ∀ u ∈ S, pairing p u = pairing q u

theorem determine (hp : p ∈ S) (h : Matches S p 0) : p = 0 := by
  by_contra hn
  exact nonzero hn ((h p hp).trans (zero_left _))

variable (S) [FiniteDimensional ℂ S]

def gram : S →ₗ[ℂ] (Fin (finrank ℂ S) → ℂ) where
  toFun v i := pairing v.val (finBasis ℂ S i).val
  map_add' _ _ := funext fun _ ↦ add_left _ _ _
  map_smul' c _ := funext fun _ ↦ smul_left _ _ c

theorem agrees (h : ∀ i, pairing p (finBasis ℂ S i).val = pairing q (finBasis ℂ S i).val) :
    Matches S p q := by
  intro u hu
  let x : S := ⟨u,hu⟩
  have he := congrArg S.subtype ((finBasis ℂ S).sum_repr x)
  simp only [map_sum,map_smul] at he
  change _ = u at he
  rw [← he,sum_right,sum_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_right,smul_right]
  exact congrArg (_ * ·) (h i)

theorem onto : Function.Surjective (gram S) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_pi,Fintype.card_fin])).mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  apply Subtype.ext
  exact determine p.prop (agrees S (fun i ↦ (congrFun hp i).trans (zero_left _).symm))

theorem exists_match (p : Poly ι) : ∃ q ∈ S, Matches S q p := by
  obtain ⟨q,hq⟩ := onto S (fun i ↦ pairing p (finBasis ℂ S i).val)
  exact ⟨_,q.prop,agrees S (fun i ↦ congrFun hq i)⟩

end Proj
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
