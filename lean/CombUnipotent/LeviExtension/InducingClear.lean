import CombUnipotent.LeviExtension.InducingSlices
import CombUnipotent.LeviExtension.InducingSums

/-! # From the full unit fibre to all Laurent coefficients -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y X : Type} [AddCommGroup Y] [Module ℂ Y] [Module Plane Y]
    [AddCommGroup X] [Module ℂ X] {F : ℕ → End ℂ Y}
    {P : Submodule Plane Y} (a : Y →ₗ[ℂ] X)

/-- Start with a lift at $(1,0)$. Split it into its finitely many homogeneous
pieces. A nonnegative shift of each one contributes its value in the required
degree after a further common nonnegative shift. -/
theorem clear_inducing_axis
    (hF : ∀ m n y, F m (F n y) = if m = n then F n y else 0)
    (hs : ∀ y, ∃ n, ∑ i ∈ Finset.range n, F i y = y)
    (hg : Graded F P) (hp : Raises F (fun y ↦ t • y))
    (ha : ∀ y, a (t • y) = a y) (ho : ∀ x, ∃ y ∈ P, a y = x)
    (z : ℤ → X) (hz : (Function.support z).Finite) :
    ∃ (n : ℕ) (y : Y), y ∈ P ∧ ∀ i : ℤ, inducingCoefficients F a y i = z (i-n) := by
  have ht : ∀ y i, inducingCoefficients F a (t • y) i = inducingCoefficients F a y (i-1) :=
    inducing_shift F a hp (u := id) rfl ha
  refine clear_finite ht ?_ z hz
  intro x d
  obtain ⟨y,hy,rfl⟩ := ho x
  obtain ⟨N,hN⟩ := hs y
  let c : ℕ → ℤ → X := fun k i ↦ if i = d then a (F k y) else 0
  have h (k : ℕ) (_ : k ∈ Finset.range N) :
      ∃ (n : ℕ) (w : Y), w ∈ P ∧ ∀ i : ℤ, inducingCoefficients F a w i = c k (i-n) := by
    refine ⟨(k-d).toNat,t ^ (d-k).toNat • F k y,P.smul_mem _ (hg y hy k),?_⟩
    intro i
    rw [shift_power ht,inducing_piece a hF]
    dsimp only [c]
    by_cases he : i - ↑(d-k).toNat = k
    · rw [ite_eq_left he,he,inducing_nat,ite_eq_left (show i - ↑(↑k-d).toNat = d by omega)]
    · rw [ite_eq_right he,ite_eq_right (show i - ↑(↑k-d).toNat ≠ d by omega)]
  obtain ⟨n,w,hw,e⟩ := clear_sum ht (Finset.range N) c h
  refine ⟨n,w,hw,fun i ↦ ?_⟩
  rw [e]
  by_cases he : i - ↑n = d
  · simp only [c,he,ite_true,← map_sum,hN]
  · simp only [c,ite_eq_right he,Finset.sum_const_zero]

end BMSZ.Theory.LeviExtension.CompactLift
