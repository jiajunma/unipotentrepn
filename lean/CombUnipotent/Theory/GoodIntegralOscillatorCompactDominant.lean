import CombUnipotent.Theory.GoodIntegralOscillatorCompactColumns

/-! # A compact polynomial for every nonnegative dominant label -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

theorem strip (h : Antitone x) (hx : ∀ i, 0 ≤ x i) :
    ∃ j ≤ n, column n j + (fun i ↦ max (x i - 1) 0) = x := by
  let s := Finset.univ.filter (fun i ↦ 0 < x i)
  by_cases hs : s.Nonempty
  · let a := s.max' hs
    have ha : 0 < x a := (Finset.mem_filter.mp (s.max'_mem hs)).2
    refine ⟨a.val + 1,a.isLt,?_⟩
    funext i
    rw [Pi.add_apply,column]
    split
    · rename_i hi
      have he := h (show i ≤ a from Fin.le_def.mpr (Nat.le_of_lt_succ hi))
      omega
    rename_i hi
    have hh : x i ≤ 0 := by
      by_contra! he
      have ht : i ≤ a := s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      exact hi (Nat.lt_succ_of_le (Fin.le_def.mp ht))
    have := hx i
    omega
  refine ⟨0,Nat.zero_le _,?_⟩
  funext i
  have he : x i ≤ 0 := le_of_not_gt fun ht ↦
    hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  have hh := le_antisymm he (hx i)
  simp [column,hh]

theorem build (h : Antitone x) (m : ℕ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ m) :
    ∃ p, Model p x := by
  induction m generalizing x with
  | zero =>
    have he : x = 0 := by
      funext i
      exact le_antisymm (by simpa using (hx i).2) (hx i).1
    exact he.symm ▸ ⟨1,Model.unit⟩
  | succ m ih =>
    obtain ⟨j,hj,he⟩ := strip h (fun i ↦ (hx i).1)
    have h₁ : Antitone (fun i ↦ max (x i - 1) 0) :=
      fun _ _ hi ↦ max_le_max (sub_le_sub_right (h hi) _) le_rfl
    obtain ⟨p,hp⟩ := ih h₁ (fun i ↦ by have := hx i; omega)
    exact ⟨_,he ▸ hp.extend hj⟩

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
