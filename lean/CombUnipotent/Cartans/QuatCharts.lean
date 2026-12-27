import CombUnipotent.Cartans.QuatPeriods

/-! # All admissible quaternionic allocations and their normal form -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Sum Roots
variable {T K B G I J : Type}

def colors (e : B ⊕ G ≃ Axis T K) (w : SignedPerm (Axis T K)) :=
  coloring e ∘ w.π.symm

def pairs (v : Axis T K → Bool) (i : T) := v (inl (i,false))

theorem pair_color {v : Axis T K → Bool} (h : Good v) (i : Doubled T) :
    v (inl i) = pairs v i.1 := by
  rcases i with ⟨i,_|_⟩
  · rfl
  · exact (h.1 i).symm

theorem colors_one (e : B ⊕ G ≃ Axis T K) : colors e 1 = coloring e := rfl

theorem colors_image (e : B ⊕ G ≃ Axis T K) (w : SignedPerm (Axis T K)) (i : Axis T K) :
    colors e w (w.π i) = coloring e i := by simp [colors]

theorem sizes [Fintype B] [Fintype G] [Fintype T] [Fintype K]
    (e : B ⊕ G ≃ Axis T K) (w : SignedPerm (Axis T K)) (h : Good (colors e w)) :
    2 * occurrences (pairs (colors e w)) false = Fintype.card B ∧
    2 * occurrences (pairs (colors e w)) true + Fintype.card K = Fintype.card G := by
  have hg : occurrences (colors e w) = occurrences (Sum.isRight (α := B) (β := G)) := by
    rw [← occurrences_reindex (colors e w) (e.trans w.π)]
    congr 1
    funext i
    exact (colors_image _ _ _).trans (coloring_apply _ _)
  obtain ⟨hb,hg⟩ := (show occurrences (colors e w) false = Fintype.card B ∧
      occurrences (colors e w) true = Fintype.card G from by rw [hg]; exact color_counts B G)
  rw [← hb,← hg]
  simp only [occurrences_eq,Axis,Doubled,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,pair_color h,h.2,Bool.true_eq_false,↓reduceIte,sum_const_zero,
    add_zero,sum_add_distrib,two_mul,sum_const,card_univ,smul_eq_mul,mul_one,and_self]

/-- Bad pairs first, then good pairs and the compact coordinates. -/
def letters (I J K : Type) : Doubled I ⊕ (Doubled J ⊕ K) ≃ Axis (I ⊕ J) K where
  toFun
    | .inl (i,b) => inl (inl i,b)
    | .inr (.inl (j,b)) => inl (inr j,b)
    | .inr (.inr a) => inr a
  invFun
    | .inl (inl i,b) => inl (i,b)
    | .inl (inr j,b) => inr (inl (j,b))
    | .inr a => inr (inr a)
  left_inv := by rintro (⟨_,_⟩|⟨_,_⟩|_) <;> rfl
  right_inv := by rintro (⟨_|_,_⟩|_) <;> rfl

theorem canonical (I J K : Type) : Good (colors (letters I J K) 1) := by
  exact ⟨by rintro (_|_) <;> rfl,fun _ ↦ rfl⟩

theorem pair_match [Fintype B] [Fintype G] [Fintype T] [Fintype K]
    (e : B ⊕ G ≃ Axis T K) (v w : SignedPerm (Axis T K))
    (hv : Good (colors e v)) (hw : Good (colors e w)) :
    ∃ p : H T, ∀ i, pairs (colors e v) (onPairs T p i) = pairs (colors e w) i := by
  obtain ⟨b,g⟩ := sizes e v hv
  obtain ⟨b',g'⟩ := sizes e w hw
  have he : occurrences (pairs (colors e w)) = occurrences (pairs (colors e v)) := by
    funext a
    cases a <;> omega
  obtain ⟨p,hp⟩ := (occurrences_iff _ _).mp he
  obtain ⟨z,rfl⟩ := onPairs_onto p
  exact ⟨z,hp⟩

end BMSZ.Counting.CartanQ
