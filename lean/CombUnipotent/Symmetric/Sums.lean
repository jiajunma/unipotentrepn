import CombUnipotent.Symmetric.Flatten

/-! # Characters and multiplicities of finite sums of induced modules -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}

open DirectSum LinearMap
variable {G I : Type} [Group G] [Fintype I] {X : I → Type} [∀ i, AddCommGroup (X i)]
  [∀ i, Module ℂ (X i)] [∀ i, FiniteDimensional ℂ (X i)]
  (A : ∀ i, Representation ℂ G (X i))

omit [∀ i, FiniteDimensional ℂ (X i)] in
theorem action_sum (g : G) :
    directSum A g = ∑ i, lof ℂ I X i ∘ₗ (A i g) ∘ₗ component ℂ I X i := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  rw [comp_apply,comp_apply,LinearMap.sum_apply,sum_eq_single i]
  · change lmap (fun j ↦ A j g) _ = _
    rw [lmap_lof,comp_apply,comp_apply,component.of]
    simp
  · intro j _ hji
    simp [component.of,Ne.symm hji]
  · simp

theorem char_sum (g : G) :
    (directSum A).character g = ∑ i, (A i).character g := by
  rw [character,action_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [trace_comp_comm',character]
  congr 1
  ext x
  simp

theorem hom_sum [Finite G] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ Y] (ρ : Representation ℂ G Y) :
    finrank ℂ (ρ.IntertwiningMap (directSum A)) =
      ∑ i, finrank ℂ (ρ.IntertwiningMap (A i)) := by
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_sum,mean_hom,char_sum,sum_mul,mean_sum]

end BMSZ.Counting.Symmetric
