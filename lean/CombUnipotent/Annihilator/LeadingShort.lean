import CombUnipotent.Annihilator.Reorder

/-! # Reduction of bounded words modulo a linear functional
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open Module Wall
open scoped Classical

variable {I A : Type} [Ring A] [Algebra ℂ A] (y : I → A)
    (hc : ∀ i j, y i * y j - y j * y i ∈ interval y 0 2)

include hc in
theorem short_zero (f : A →ₗ[ℂ] ℂ) (n : ℕ)
    (h : ∀ s : Multiset I, s.card < n → f (word y s.toList) = 0) :
    interval y 0 n ≤ f.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,⟨_,hl⟩,rfl⟩
  induction l using WellFounded.induction (measure (List.length (α := I))).wf with
  | _ l ih =>
    let s : Multiset I := l
    have hp : l.Perm s.toList := Multiset.coe_eq_coe.mp (Multiset.coe_toList s).symm
    have hle : interval y 0 l.length ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q,⟨_,hq⟩,rfl⟩
      exact ih q hq (Nat.zero_le _) (lt_trans hq hl)
    exact (Submodule.sub_mem_iff_left f.ker (h s hl)).mp
      (hle (swap_error y hc hp))

include hc in
theorem leading_product (f : A →ₗ[ℂ] ℂ) (r : Multiset I)
    (h : ∀ s : Multiset I, f (word y s.toList) = if s = r then 1 else 0)
    (s t : Multiset I) (hd : s.card + t.card ≤ r.card) :
    f (word y s.toList * word y t.toList) = if s+t = r then 1 else 0 := by
  let l := s.toList ++ t.toList
  have hp : l.Perm (s+t).toList := by
    apply Multiset.coe_eq_coe.mp
    simp only [l, ← Multiset.coe_add, Multiset.coe_toList]
  have e : word y s.toList * word y t.toList = word y l := by simp [l,word]
  have hle : interval y 0 l.length ≤ f.ker := by
    apply short_zero y hc
    intro u hu
    have hn : u ≠ r := by
      rintro rfl
      simp only [l, List.length_append, Multiset.length_toList] at hu
      omega
    rw [h, ite_eq_right hn]
  have hz := LinearMap.mem_ker.mp (hle (swap_error y hc hp))
  rw [map_sub, sub_eq_zero, h] at hz
  rwa [e]

end BMSZ.Counting.Continuation.AV.Word
