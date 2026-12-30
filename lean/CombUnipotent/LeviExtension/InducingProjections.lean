import CombUnipotent.LeviExtension.ComponentIdempotent
import CombUnipotent.LeviExtension.ComponentOrthogonal
import CombUnipotent.LeviExtension.VanishingComponent
import CombUnipotent.LeviExtension.InducingCoefficients

/-! # Read homogeneous projections and their vanishing on split polynomial blocks -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y X : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [AddCommGroup X] [Module ℂ X] {F : ℕ → End ℂ Y}

/-- Shifted row projections imply the orthogonal projection identity globally.
The finite reconstruction set may depend on the vector. -/
theorem inducing_projections {J : Type} {ι : J → Type}
    {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)} {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}
    {r : ∀ j, ι j → ℕ}
    (hf : ∀ j n y, π j (F n y) = piece (r j) n (π j y))
    (hs : ∀ y, ∃ S : Finset J, ∑ j ∈ S, b j (π j y) = y)
    (m n : ℕ) (y : Y) :
    F m (F n y) = if m = n then F n y else 0 := by
  have hh : ∀ x : Y, (∀ j, π j x = 0) → x = 0 := by
    intro x hx
    obtain ⟨S,hS⟩ := hs x
    rw [← hS]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hx,map_zero]
  apply sub_eq_zero.mp
  apply hh
  intro j
  rw [map_sub,hf,hf,sub_eq_zero]
  by_cases h : m = n
  · subst m
    rw [ite_eq_left (rfl : n = n),hf]
    exact funext fun i ↦ component_idem _ _ _
  · rw [ite_eq_right h,map_zero]
    exact funext fun i ↦ component_orthogonal _ _ _ _ h

/-- If all Laurent coefficients vanish, the original polynomial restricts
to zero on the entire inducing line in every block coordinate. -/
theorem inducing_vanish (a : Y →ₗ[ℂ] X) {ι : Type}
    (π : Y →ₗ[Plane] (ι → Plane)) (r : ι → ℕ) (c : X →ₗ[ℂ] (ι → ℂ))
    (hf : ∀ n y, π (F n y) = piece r n (π y))
    (hc : ∀ y i, MvPolynomial.eval ![1,0] (π y i) = c (a y) i)
    (hs : ∀ y, ∃ n, ∑ k ∈ Finset.range n, F k y = y)
    {y : Y} (hy : inducingCoefficients F a y = 0) (i : ι) :
    project t ![1,0] (π y i) = 0 := by
  have h (k : ℕ) : project t ![1,0] (π (F k y) i) = 0 := by
    have hk := congrFun hy (↑k : ℤ)
    rw [inducing_nat,Pi.zero_apply] at hk
    have he := hc (F k y) i
    rw [hk,map_zero,Pi.zero_apply,hf] at he
    rw [hf]
    exact vanishing_component (r i) k (π y i) he
  obtain ⟨n,hn⟩ := hs y
  rw [← hn,map_sum,Finset.sum_apply,map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ h k

end BMSZ.Theory.LeviExtension.CompactLift
