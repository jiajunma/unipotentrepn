import CombUnipotent.Annihilator.WordSpan
import Mathlib.Data.Multiset.Sum

/-! # Put a prescribed alphabet on the right in the PBW basis -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open Module
open scoped Classical

variable {I J : Type}

open Sum

/-- The first component is the left word in the right summand.
The left summand is reserved for the final Borel factors. -/
def pair (p : Multiset I × Multiset J) : List (J ⊕ I) :=
  p.1.toList.map inr ++ p.2.toList.map inl

theorem pair_coeff (s : Multiset I) (t : Multiset J) :
    (pair (s,t) : Multiset (J ⊕ I)) = s.map inr + t.map inl := by
  change (s.toList : Multiset I).map inr + (t.toList : Multiset J).map inl = _
  rw [Multiset.coe_toList,Multiset.coe_toList]

theorem pair_bijective :
    Function.Bijective (fun p : Multiset I × Multiset J ↦ (pair p : Multiset (J ⊕ I))) := by
  constructor
  · rintro ⟨s,t⟩ ⟨u,v⟩ h
    change (pair (s,t) : Multiset (J ⊕ I)) = (pair (u,v) : Multiset (J ⊕ I)) at h
    rw [pair_coeff,pair_coeff] at h
    have e : s = u := by
      apply Multiset.ext.mpr
      intro i
      have he (w : Multiset J) : (w.map inl : Multiset (J ⊕ I)).count (inr i) = 0 := by
        rw [Multiset.count_eq_zero]
        simp
      simpa only [Multiset.count_add,Multiset.count_map_eq_count' (Sum.inr : I → J ⊕ I) _ Sum.inr_injective,he,
        add_zero] using congrArg (Multiset.count (Sum.inr i : J ⊕ I)) h
    subst u
    have hv : t = v := Multiset.map_injective Sum.inl_injective (add_left_cancel h)
    rw [hv]
  · intro l
    induction l using Multiset.induction_on with
    | empty => exact ⟨(0,0),by simp [pair_coeff]⟩
    | cons a l ih =>
      obtain ⟨⟨s,t⟩,rfl⟩ := ih
      cases a with
      | inl j =>
        refine ⟨(s,j ::ₘ t),?_⟩
        simp only [pair_coeff,Multiset.map_cons,Multiset.add_cons]
      | inr i =>
        refine ⟨(i ::ₘ s,t),?_⟩
        simp only [pair_coeff,Multiset.map_cons,Multiset.cons_add]

theorem pair_word {A : Type} [Ring A] (y : J ⊕ I → A) (s : Multiset I) (t : Multiset J) :
    word y (pair (s,t)) = word (fun i ↦ y (inr i)) s.toList *
      word (fun j ↦ y (inl j)) t.toList := by
  simp [pair,word,List.map_map,Function.comp_def]

end BMSZ.Counting.Continuation.AV.Word
