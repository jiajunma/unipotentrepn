import CombUnipotent.LeviExtension.InducedHomeValues
import CombUnipotent.LeviExtension.InducedHomeRead
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The two matrix readings give a continuous coordinate map on the group. -/
theorem levi_home_coordinates [TopologicalSpace H] [IsTopologicalGroup H] (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (hr : Continuous ρ) (P : Subgroup H) (hP : ∀ g, g ∈ P ↔ leviParabolic l C s (ρ g)) : ∃ r : P → X × Z, Continuous r ∧ ∀ p : P, leviBlock l 1 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))) = (r p).1.val ∧ leviBlock l 2 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))) = (r p).2.val := by
  have hval : ∀ p : P,
      leviBlock l 1 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))) ∈ X ∧
        leviBlock l 2 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))) ∈ Z :=
    fun p =>
      levi_home_values l hl C s hc hs hgC hgs hC hS X Z hX hZ (ρ p.val)
        ((hP p.val).mp p.property)
  have hrP : Continuous (fun p : P => ρ p.val) := hr.comp continuous_subtype_val
  have hA : Continuous (fun p : P =>
      leviBlock l 1 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val)))) :=
    (levi_home_read l s 1).comp hrP
  have hB : Continuous (fun p : P =>
      leviBlock l 2 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val)))) :=
    (levi_home_read l s 2).comp hrP
  refine ⟨fun p =>
      (⟨leviBlock l 1 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))),
          (hval p).1⟩,
        ⟨leviBlock l 2 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))),
          (hval p).2⟩), ?_, ?_⟩
  · exact (hA.subtype_mk fun p => (hval p).1).prodMk
      (hB.subtype_mk fun p => (hval p).2)
  · intro p
    exact ⟨rfl, rfl⟩

end BMSZ.Theory.LeviExtension
