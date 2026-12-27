import CombUnipotent.Specht.BlockAverage
import Mathlib.Algebra.BigOperators.Pi

/-! # Component characters and the cross action for split coordinates in type D

At parameter zero each split line contributes a copy of the group of units of ℤ.
Inversion acts trivially on these units. We work directly with complex characters
of the component group.
-/

noncomputable section

namespace BMSZ.Counting.Wreath.TypeD
open Equiv Finset SignedPerm
open scoped Classical

variable {I J K : Type} [Fintype K]

abbrev ComponentChar (K : Type) := (K → ℤˣ) →* ℂ

/-- Choose the coordinates on which the sign character is nontrivial. -/
def signChar (m : K → Bool) : ComponentChar K where
  toFun x := ∏ i, if m i then ((x i : ℤ) : ℂ) else 1
  map_one' := by simp
  map_mul' x y := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    cases m i <;> simp

theorem signChar_test (m : K → Bool) (i : K) :
    signChar m (Pi.mulSingle i (-1)) = if m i then -1 else 1 := by
  unfold signChar
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.mulSingle_eq_of_ne hj]
  · simp

theorem signChar_bijective : Function.Bijective (signChar (K := K)) := by
  constructor
  · intro m l he
    funext i
    have hi := DFunLike.congr_fun he (Pi.mulSingle i (-1))
    rw [signChar_test, signChar_test] at hi
    cases h : m i <;> cases h' : l i <;> first | rfl | norm_num [h, h'] at hi
  · intro χ
    refine ⟨fun i ↦ decide (χ (Pi.mulSingle i (-1)) ≠ 1), ?_⟩
    apply MonoidHom.functions_ext
    intro i x
    rcases Int.units_eq_one_or x with rfl | rfl
    · simp
    · rw [signChar_test]
      have hs : χ (Pi.mulSingle i (-1)) * χ (Pi.mulSingle i (-1)) = 1 := by
        rw [← map_mul, ← Pi.mulSingle_mul, Int.units_mul_self]
        simp
      rcases mul_self_eq_one_iff.mp hs with h | h <;> norm_num [h]

/-- Basis labels for the standard parameters on a maximally split Cartan. -/
def signEquiv (K : Type) [Fintype K] : (K → Bool) ≃ ComponentChar K :=
  Equiv.ofBijective signChar signChar_bijective

theorem component_card (n : ℕ) : Nat.card (ComponentChar (Fin n)) = 2 ^ n := by
  rw [← Nat.card_congr (signEquiv (Fin n)), Nat.card_eq_fintype_card]
  simp

/-- Pull back a character by a signed permutation on split components. -/
def cross (g : SignedPerm K) (χ : ComponentChar K) : ComponentChar K :=
  χ.comp (MonoidHom.mk' (fun x i ↦ x (g.π i)) (fun _ _ ↦ rfl))

omit [Fintype K] in
theorem inversion (g : SignedPerm K) (χ : ComponentChar K) (x : K → ℤˣ) :
    cross g χ x = χ (fun i ↦ if g.ε i = 1 then x (g.π i) else (x (g.π i))⁻¹) := by
  simp only [Int.units_inv_eq_self, ite_self]
  rfl

theorem cross_signChar (g : SignedPerm K) (m : K → Bool) :
    cross g (signChar m) = signChar (m ∘ g.π.symm) := by
  refine MonoidHom.ext fun x ↦ ?_
  change (∏ i, if m i then ((x (g.π i) : ℤ) : ℂ) else 1) =
    ∏ i, if (m ∘ g.π.symm) i then ((x i : ℤ) : ℂ) else 1
  rw [← Equiv.prod_comp g.π (fun i ↦ if (m ∘ g.π.symm) i then ((x i : ℤ) : ℂ) else 1)]
  simp only [Function.comp_apply, symm_apply_apply]

/-- The parity condition is imposed on the entire stabilizer. -/
theorem split_stabilizer (e : I ⊕ J ≃ K) (g : even K) :
    cross g.val (signChar (coloring e)) = signChar (coloring e) ↔
      ∃ x : SignedPerm I × SignedPerm J, block e x = g.val := by
  rw [cross_signChar, signChar_bijective.1.eq_iff, block_range, ← fixes_symm]
  exact funext_iff

variable {n : ℕ}

def standardChar (r : Fin (n+1)) : ComponentChar (Fin n) := signChar (coloring (cuts r))

theorem cross_iff (m : Fin n → Bool) (r : Fin (n+1)) :
    (∃ g : even (Fin n), cross g.val (standardChar r) = signChar m) ↔ cutSize m = r := by
  constructor
  · rintro ⟨g, hg⟩
    rw [standardChar, cross_signChar, signChar_bijective.1.eq_iff] at hg
    apply Fin.ext
    change weight m = r.val
    rw [← hg, weight_permute, weight_coloring, Fintype.card_fin]
  · intro hm
    let b := fiberColors r ⟨m, hm⟩
    let p := move (cuts r) b
    refine ⟨⟨permute p, mem_even.mpr (parity_permute p)⟩, ?_⟩
    rw [standardChar, cross_signChar]
    exact congrArg signChar (moved (cuts r) b)

/-- There is just one orbit at each weight, including the two endpoints. -/
theorem unique_weight (χ : ComponentChar (Fin n)) :
    ∃! r : Fin (n+1), ∃ g : even (Fin n), cross g.val (standardChar r) = χ := by
  obtain ⟨m, rfl⟩ := signChar_bijective.2 χ
  exact ⟨cutSize m, (cross_iff m _).mpr rfl, fun r hr ↦ ((cross_iff m r).mp hr).symm⟩

end BMSZ.Counting.Wreath.TypeD
