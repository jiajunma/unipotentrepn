import CombUnipotent.LeviExtension.InducingCoefficients
import CombUnipotent.AC.ReesGradedSupport

/-! # Laurent support and slices in the actual submodule -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y X : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X] [Module ℂ X]
    {F : ℕ → End ℂ Y} (a : Y →ₗ[ℂ] X)
    (hF : ∀ m n y, F m (F n y) = if m = n then F n y else 0)

include hF in
theorem inducing_piece (n : ℕ) (y : Y) (i : ℤ) :
    inducingCoefficients F a (F n y) i =
      if i = n then inducingCoefficients F a y i else 0 := by
  by_cases hi : i < 0
  · rw [inducing_neg F a _ hi,ite_eq_right (show i ≠ (↑n : ℤ) by omega)]
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, i = ↑m := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [inducing_nat,inducing_nat,hF]
  by_cases h : m = n
  · subst m
    simp only [ite_true]
  · rw [ite_eq_right h,map_zero,ite_eq_right (show (↑m : ℤ) ≠ ↑n by omega)]

include hF in
theorem inducing_support (hs : ∀ y, ∃ n, ∑ i ∈ Finset.range n, F i y = y) (y : Y) :
    (Function.support (inducingCoefficients F a y)).Finite :=
  BMSZ.AC.Rees.homogeneous_support _ F (inducing_piece a hF) hs y

include hF in
/-- The projected vector lies in the chosen lattice, including for negative indices. -/
theorem inducing_slice [Module Plane Y] {P : Submodule Plane Y}
    (hg : Graded F P) (x : Y) (hx : x ∈ P) (i : ℤ) :
    ∃ y ∈ P, inducingCoefficients F a y =
      fun n : ℤ ↦ if n = i then inducingCoefficients F a x i else 0 := by
  by_cases hi : i < 0
  · exact ⟨0,P.zero_mem,by simp only [map_zero,inducing_neg F a _ hi,ite_self]; rfl⟩
  refine ⟨F i.toNat x,hg x hx i.toNat,?_⟩
  funext m
  rw [inducing_piece a hF,Int.toNat_of_nonneg (by omega : 0 ≤ i)]
  by_cases hm : m = i
  · subst m; rfl
  · rw [ite_eq_right hm,ite_eq_right hm]

end BMSZ.Theory.LeviExtension.CompactLift
