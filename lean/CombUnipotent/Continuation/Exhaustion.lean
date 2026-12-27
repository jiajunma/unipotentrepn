import CombUnipotent.Continuation.AtomPair
import CombUnipotent.JInduction.Expansion

/-! # Exhaustion and uniqueness from the regular character -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

variable {G H L V : Type} [Group G] [Group H] [Finite G] [Finite H]
  [Fintype L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (S : Resolution G L)

/-- Parseval's formula for one finite representation. -/
theorem square_sum (ρ : Representation ℂ G V) :
    ∑ l, S.mult ρ l * S.mult ρ l = finrank ℂ (ρ.IntertwiningMap ρ) := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum,mean_hom]
  conv_rhs => enter [1,g,1]; rw [S.expansion]
  simp only [sum_mul,mul_assoc,mean_sum,mean_mul,Nat.cast_mul]
  exact sum_congr rfl fun l _ ↦ congrArg ((S.mult ρ l : ℂ) * ·) (by
    rw [← mean_hom,hom_symm])

/-- Every simple character occurs under exactly one original index. -/
theorem unique_index (ρ : Representation ℂ G V) (hi : ρ.IsIrreducible) :
    ∃! l, (S.action l).character = ρ.character := by
  have hs := square_sum S ρ
  rw [IsIrreducible.finrank_intertwiningMap_self] at hs
  have hex : ∃ l, 0 < S.mult ρ l := by
    by_contra! hn
    simp [fun l ↦ Nat.eq_zero_of_le_zero (hn l)] at hs
  obtain ⟨l,hl⟩ := hex
  refine ⟨l,(simple_pos (S.simple l) hi).mp hl,?_⟩
  intro k he
  by_contra hne
  have hk : 0 < S.mult ρ k := (simple_pos (S.simple k) hi).mpr he
  have ht := add_le_sum (f := fun j ↦ S.mult ρ j * S.mult ρ j)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ k) (mem_univ l) hne
  rw [hs] at ht
  have := Nat.mul_pos hk hk
  have := Nat.mul_pos hl hl
  omega

theorem distinct_index {k l : L} (he : (S.action k).character = (S.action l).character) :
    k = l := (unique_index S _ (S.simple l)).unique he rfl

/-- Restrict the regular representation to a subgroup. The sum of
multiplicities weighted by degrees is the index times the given degree. -/
theorem subgroup_sum (φ : H →* G) (hinj : Function.Injective φ)
    (ρ : Representation ℂ H V) :
    (∑ l, (S.action l).character 1 *
      finrank ℂ (ρ.IntertwiningMap ((S.action l).comp φ))) =
      (Nat.card H : ℂ)⁻¹ * (Nat.card G * ρ.character 1) := by
  let := Fintype.ofFinite H
  have hx l g : character ((S.action l).comp φ) g = (S.action l).character (φ g) := rfl
  have he (g) : φ g = 1 ↔ g = 1 := map_eq_one_iff φ hinj
  simp only [mean_hom,hx,← mean_mul,← mean_sum,← mul_assoc,← sum_mul,S.regular_action,
    ite_mul,zero_mul,he]
  rw [mean_eq,sum_ite_eq',ite_eq_left (mem_univ _),inv_one,mul_assoc]

theorem restrict_cover (φ : H →* G) (hinj : Function.Injective φ)
    (ρ : Representation ℂ H V) (hi : ρ.IsIrreducible) :
    ∃ l, 0 < finrank ℂ (ρ.IntertwiningMap ((S.action l).comp φ)) := by
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) ρ.asModule
  have hv : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  by_contra! hn
  have hd := subgroup_sum S φ hinj ρ
  simp only [fun l ↦ Nat.eq_zero_of_le_zero (hn l),Nat.cast_zero,mul_zero,sum_const_zero,
    char_one] at hd
  exact (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne'))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne') (Nat.cast_ne_zero.mpr
      (finrank_pos (R := ℂ) (M := V)).ne'))) hd.symm

end BMSZ.Counting.Continuation
