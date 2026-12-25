import CombUnipotent.CountingProof.OrthogonalStep

/-!
# The coefficients in Proposition 10.11 and the image in Proposition 11.4

The old total-count identities and the injection into candidate pairs
give equality in each class. Pushing forward by the two component
signature formula preserves all multiplicities.
-/

namespace DualPart
open BMSZ.Orbit SignatureCounts
variable {dp : DualPart} {b : Bool} {x y : ℕ} {c : TailClass} {u : Exponent} {ρ : PBP}

theorem bd_step_perm (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (ih : Recovers (bdList dp b ∅) (recurse b dp)) (c : TailClass) :
    ((part (bdList (x :: y :: dp) b ∅) c).map record).Perm
      (candidates ((x-y)/2+1) (decide (first dp < y)) (bdList dp b ∅) c) := by
  apply perm_parts (bd_step_subperm h) (bd_total h) _ c
  intro d
  rw [recurse_pair]
  simpa only [List.length_map] using
    (ih.candidates ((x-y)/2+1) (y-1) (decide (first dp < y)) d).length_eq

theorem bd_step_recovers (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (ih : Recovers (bdList dp b ∅) (recurse b dp)) :
    Recovers (bdList (x :: y :: dp) b ∅) (recurse b (x :: y :: dp)) := by
  intro c
  rw [recurse_pair]
  refine List.Perm.trans ?_ (ih.candidates _ _ _ c)
  have hp := (bd_step_perm h ih c).map (combined (y-1))
  rw [List.map_map] at hp
  refine List.Perm.trans (List.Perm.of_eq (List.map_congr_left ?_)) hp
  intro τ ht
  exact (bd_step_numbers h (mem_part.mp ht).1 τ.isDescent_descended
    τ.descended.isDescent_descended).2

/-- Simultaneously in all three classes, for every good-parity dual
orbit of B or D with the special shapes. -/
theorem bd_recovers {dp : DualPart} (h : OrbitInput dp (bdLabel b)) :
    Recovers (bdList dp b ∅) (recurse b dp) := by
  match dp with
  | [] =>
    cases b
    · exact bd_empty_D h
    · exact bd_one_B h (by decide)
  | [x] =>
    cases b
    · exact absurd (h.length_D rfl) (by simp)
    · exact bd_one_B h (by simp)
  | x :: y :: dp => exact bd_step_recovers h (bd_recovers (bd_rest h))

/-- Every coefficient agrees with literal enumeration, for the empty
primitive selection. No specialization of either variable is needed. -/
theorem prop_10_11_special (h : OrbitInput dp (bdLabel b)) (c : TailClass) (u : Exponent) :
    coeff ((byTail dp b ∅).get c) u = coeff ((recurse b dp).get c) u := by
  rw [byTail_eq,← part_terms]
  exact (bd_recovers h c).count_eq u

theorem prop_10_11_polynomial {R : Type*} [CommSemiring R] (h : OrbitInput dp (bdLabel b))
    (c : TailClass) (p q : R) :
    evaluate ((byTail dp b ∅).get c) p q = evaluate ((recurse b dp).get c) p q := by
  rw [byTail_eq,← part_terms]
  exact ((bd_recovers h c).map _).sum_eq

/-- Exact image in tail coordinates, with a unique preimage for each
admissible pair. The special shapes use the same first row for both
B labels. -/
theorem prop_11_4_coordinates (h : OrbitInput (x :: y :: dp) (bdLabel b)) :
    (∃! τ : PBP, τ ∈ bdList (x :: y :: dp) b ∅ ∧ tailClass τ = c ∧
      τ.tailExp = u ∧ τ.descended.descended = ρ) ↔
    u ∈ (tailD ((x-y)/2+1)).get c ∧ ρ ∈ bdList dp b ∅ ∧
      (y = first dp → tailClass ρ = .DD ∨ (tailClass ρ = .RC ∧ HasSC c u)) := by
  have hp := bd_step_perm h (bd_recovers (bd_rest h)) c
  have hle : first dp ≤ y := by
    cases dp with
    | nil => exact Nat.zero_le _
    | cons z zs => exact h.tail.head_ge
  have he : decide (first dp < y) = false ↔ y = first dp := by simp; omega
  rw [← he,← mem_candidates (Nat.succ_pos _),← hp.mem_iff,List.mem_map]
  simp only [record,Prod.mk.injEq,mem_part]
  constructor
  · rintro ⟨τ,⟨ht,hc,hu,hd⟩,_⟩
    exact ⟨τ,⟨ht,hc⟩,hu,hd⟩
  · rintro ⟨τ,⟨ht,hc⟩,hu,hd⟩
    refine ⟨τ,⟨ht,hc,hu,hd⟩,?_⟩
    rintro σ ⟨hs,hc',hu',hd'⟩
    obtain ⟨he₁,hs₁⟩ := mem_bdSpecial.mp hs
    obtain ⟨he₂,ht₂⟩ := mem_bdSpecial.mp ht
    exact prop_11_4_injective (ρ := ρ) hs₁ ht₂ (bd_orthogonal he₁) (he₁.trans he₂.symm)
      σ.isDescent_descended (by rw [← hd']; exact σ.descended.isDescent_descended)
      τ.isDescent_descended (by rw [← hd]; exact τ.descended.isDescent_descended)
      ((bd_tail h hs).perm_of_class (bd_tail h ht) (hc'.trans hc.symm) (hu'.trans hu.symm))

end DualPart
