import CombUnipotent.Symmetric.MarkedChamber
import CombUnipotent.Symmetric.MarkedReflections

/-! # Correct a permutation of the letters by an imaginary Weyl element -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv OAI.Saxl
open scoped Classical

variable {n : ℕ} (x : Marked n) (o : S n) (g : x.bare.stab)

def oriented (i : Fin n) := x.firstEnd o (g.val i) ↔ x.firstEnd o i

theorem oriented_partner (i : Fin n) : x.oriented o g (x.partner i) ↔ x.oriented o g i := by
  by_cases hi : x.partner i = i
  · rw [hi]
  have hc := (x.mem_bare _).mp g.prop
  have hgi : x.partner (g.val i) ≠ g.val i := by rw [hc]; exact g.val.injective.ne hi
  unfold oriented
  rw [← hc, x.mate_first o _ hgi, x.mate_first o _ hi, not_iff_not]

def reorient (i : Fin n) := if x.oriented o g i then i else x.partner i

theorem reorient_twice : Function.Involutive (x.reorient o g) := by
  intro i
  by_cases h : x.oriented o g i <;> simp [reorient, h, x.oriented_partner, x.twice i]

def flips : S n :=
  ⟨x.reorient o g, x.reorient o g, x.reorient_twice o g, x.reorient_twice o g⟩

theorem flips_mem : x.flips o g ∈ x.imaginaryWeyl false := by
  apply x.mem_of_linked
  intro i
  change x.linked false i (x.reorient o g i)
  unfold reorient
  split
  · exact Or.inl rfl
  · by_cases hi : x.partner i = i
    · exact Or.inl hi.symm
    exact Or.inr ((x.linear_iff _ _).mpr ⟨Ne.symm hi, rfl⟩)

theorem flips_correct : x.chamber false o (g.val * x.flips o g) := by
  let p : x.bare.stab := g * ⟨x.flips o g, x.imaginary_le false (x.flips_mem o g)⟩
  apply (x.chamber_iff false o p).mpr
  intro i j hij
  obtain ⟨hne, rfl⟩ := (x.linear_iff _ _).mp hij
  rw [← (x.mem_bare _).mp p.prop]
  change x.firstEnd o (g.val (x.reorient o g i)) ↔ x.firstEnd o i
  unfold reorient
  split
  · exact ‹x.oriented o g i›
  · next h =>
    have hc := (x.mem_bare _).mp g.prop
    have hgi : x.partner (g.val i) ≠ g.val i := by rw [hc]; exact g.val.injective.ne hne.symm
    rw [← hc, x.mate_first o _ hgi]
    unfold oriented at h
    tauto

theorem singles_mem : x.bare.restrict true g ∈ x.imaginaryWeyl true := by
  apply x.mem_of_linked
  intro i
  change x.linked true i (if x.partner i = i ↔ true = true then g.val i else i)
  by_cases hi : x.partner i = i
  · simp only [hi, iff_self, ite_true]
    by_cases he : i = g.val i
    · exact Or.inl he
    exact Or.inr ((x.unitary_iff _ _).mpr
      ⟨he, hi, by rw [(x.mem_bare _).mp g.prop, hi]⟩)
  · simp [hi, linked]

theorem singles_correct : x.chamber true o (g.val * x.bare.restrict true g⁻¹) := by
  let p : x.bare.stab := g * ⟨_, x.imaginary_le true (x.singles_mem g⁻¹)⟩
  apply (x.chamber_iff true o p).mpr
  have he (i : Fin n) (hi : x.partner i = i) : p.val i = i := by
    change g.val (if x.partner i = i ↔ true = true then g.val⁻¹ i else i) = i
    simp [hi]
  intro i j hij
  obtain ⟨_, hi, hj⟩ := (x.unitary_iff _ _).mp hij
  rw [he i hi, he j hj]

theorem imaginary_factor (u : Bool) :
    ∃ b a : x.bare.stab, x.chamber u o b.val ∧ a.val ∈ x.imaginaryWeyl u ∧ g = b * a := by
  obtain ⟨w, hw, hc⟩ : ∃ w : S n, w ∈ x.imaginaryWeyl u ∧ x.chamber u o (g.val * w) := by
    cases u
    · exact ⟨_, x.flips_mem o g, x.flips_correct o g⟩
    · exact ⟨_, x.singles_mem g⁻¹, x.singles_correct o g⟩
  let a : x.bare.stab := ⟨w, x.imaginary_le u hw⟩
  exact ⟨g * a, a⁻¹, hc, (x.imaginaryWeyl u).inv_mem hw, by simp⟩

end BMSZ.Counting.Symmetric.Marked
