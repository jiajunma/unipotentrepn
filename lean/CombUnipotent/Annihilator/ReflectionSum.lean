import CombUnipotent.Annihilator.PositiveBracket
import CombUnipotent.Annihilator.RootImages

/-! # The sum of the roots reversed by one reflection -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem reflection_sum (a : R.positive) :
    (∑ b ∈ R.positive, b) - R.reflect a (∑ b ∈ R.positive, b) =
      (2 : ℕ) • ∑ b ∈ R.positive.filter (fun b ↦ -R.reflect a b ∈ R.positive), b := by
  let s := R.reflect a
  let p : B.Weight → Prop := fun b ↦ -s b ∈ R.positive
  let F := R.positive.filter p
  let G := R.positive.filter (fun b ↦ ¬p b)
  have hs (b : B.Weight) : s (s b) = b := s.symm_apply_apply b
  have hn (b : B.Weight) : -s (-s b) = b := by
    rw [map_neg, neg_neg, hs]
  -- Negating the reflection permutes the roots whose images are negative.
  have hF (b : B.Weight) (hb : b ∈ F) : -s b ∈ F := by
    obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨hp, ?_⟩
    change -s (-s b) ∈ R.positive
    rwa [hn]
  have hsumF : (∑ b ∈ F, s b) = -(∑ b ∈ F, b) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun b _ ↦ -s b) hF ?_ ?_ ?_
    · intro b _ c _ h
      exact s.injective (neg_injective h)
    · intro b hb
      exact ⟨-s b, hF b hb, hn b⟩
    · intro b _
      exact (neg_neg (s b)).symm
  -- The reflection itself permutes the remaining positive roots.
  have hG (b : B.Weight) (hb : b ∈ G) : s b ∈ G := by
    obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hb
    have him : s b ∈ R.positive ∨ -s b ∈ R.positive :=
      R.root_images (R.reflection a) ⟨b, hb⟩
    refine Finset.mem_filter.mpr ⟨him.resolve_right hp, ?_⟩
    change -s (s b) ∉ R.positive
    rw [hs]
    exact R.neg_not_positive ⟨b, hb⟩
  have hsumG : (∑ b ∈ G, s b) = ∑ b ∈ G, b := by
    refine Finset.sum_bij (fun b _ ↦ s b) hG ?_ ?_ ?_
    · intro b _ c _ h
      exact s.injective h
    · intro b hb
      exact ⟨s b, hG b hb, hs b⟩
    · intro b _
      rfl
  have hsplit : (∑ b ∈ F, b) + (∑ b ∈ G, b) = ∑ b ∈ R.positive, b :=
    Finset.sum_filter_add_sum_filter_not R.positive p (fun b ↦ b)
  change (∑ b ∈ R.positive, b) - s (∑ b ∈ R.positive, b) =
    (2 : ℕ) • ∑ b ∈ F, b
  rw [← hsplit, map_add, map_sum, map_sum, hsumF, hsumG, two_smul]
  abel

end BMSZ.Counting.Continuation.AV.Flag.Roots
