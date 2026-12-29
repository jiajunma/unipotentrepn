import CombUnipotent.Symmetric.MarkedCrossSigns

/-! # Label all ordinary linear families at any lattice translate -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Roots
open scoped Classical

variable {n p : ℕ} {x : Marked n} {w : Fin n → ℤ} {u : Bool}

theorem translate_add (w β ν : Fin n → ℤ) :
    translateWeight (translateWeight w β) ν = translateWeight w (β + ν) := by
  funext i
  simp [translateWeight, mul_add, add_assoc]

namespace Ordinary

def reindex (x : Marked n) (u : Bool) (w β : Fin n → ℤ) :
    x.Ordinary u w ≃ x.Ordinary u (translateWeight w β) where
  toFun γ := {
    atWeight ν := γ.atWeight (β + ν)
    translated ν μ := by rw [← add_assoc, γ.translated]
    differential ν := by rw [translate_add]; exact γ.differential _ }
  invFun γ := {
    atWeight ν := γ.atWeight (-β + ν)
    translated ν μ := by rw [← add_assoc, γ.translated]
    differential ν := by
      have h := γ.differential (-β + ν)
      rw [translate_add, add_neg_cancel_left] at h
      exact h }
  left_inv γ := Ordinary.ext fun ν z ↦ congrArg (fun k ↦ γ.atWeight k z) (add_neg_cancel_left β ν)
  right_inv γ := Ordinary.ext fun ν z ↦ congrArg (fun k ↦ γ.atWeight k z) (neg_add_cancel_left β ν)

def marking (γ : x.Ordinary false w) (β : Fin n → ℤ) : Marked n where
  partner := x.partner
  twice := x.twice
  plus i := if hi : x.partner i = i then decide (γ.atWeight β (x.signAt i hi) = -1) else false
  single i := by
    intro h
    split at h
    · assumption
    · contradiction

theorem marking_sign (γ : x.Ordinary false w) (β : Fin n → ℤ) (i : Fin n) (hi : x.partner i = i) :
    γ.atWeight β (x.signAt i hi) = if (γ.marking β).plus i then -1 else 1 := by
  rcases sign_cases (γ.atWeight β) i hi with h | h <;> norm_num [marking, hi, h]

theorem marking_iff (γ : x.Ordinary false w) (β : Fin n → ℤ) {y : Marked n}
    (hp : y.partner = x.partner) :
    γ.marking β = y ↔ x.Reads y.plus (reindex x false w β γ) := by
  have hs (i : Fin n) (hi : x.partner i = i) :
      (reindex x false w β γ).atWeight 0 (x.signAt i hi) =
        if (γ.marking β).plus i then -1 else 1 := by
    change γ.atWeight (β + 0) _ = _
    rw [add_zero]
    exact γ.marking_sign β i hi
  constructor
  · rintro rfl
    exact hs
  · intro he
    refine Marked.ext ?_ ?_
    · exact hp.symm
    funext i
    by_cases hi : x.partner i = i
    · have hv := he i hi
      rw [hs] at hv
      cases h₁ : (γ.marking β).plus i <;> cases h₂ : y.plus i <;>
        first | rfl | norm_num [h₁, h₂] at hv
    · have h : y.plus i ≠ true := fun h ↦ hi ((congrArg (fun g : S n ↦ g i) hp.symm).trans (y.single i h))
      simp [marking, hi, h]

def markings (β : Fin n → ℤ) (h : x.circleTest false w) :
    x.Ordinary false w ≃ {y : Marked n // y.partner = x.partner} := by
  let e := reindex x false w β
  have ht : x.circleTest false (translateWeight w β) :=
    (x.ordinary_iff _ _).mp (e.nonempty_congr.mp ((x.ordinary_iff _ _).mpr h))
  refine Equiv.ofBijective (fun γ ↦ ⟨γ.marking β, rfl⟩) ⟨?_, ?_⟩
  · intro γ δ he
    have hm : γ.marking β = δ.marking β := congrArg Subtype.val he
    apply e.injective
    apply (x.unique_reads (δ.marking β).plus ht).unique
    · exact (γ.marking_iff β (y := δ.marking β) rfl).mp hm
    · exact (δ.marking_iff β (y := δ.marking β) rfl).mp rfl
  · rintro ⟨y, hy⟩
    obtain ⟨γ, hγ, _⟩ := x.unique_reads y.plus ht
    obtain ⟨δ, rfl⟩ := e.surjective γ
    exact ⟨δ, Subtype.ext ((δ.marking_iff β hy).mpr hγ)⟩

end Ordinary

end BMSZ.Counting.Symmetric.Marked
