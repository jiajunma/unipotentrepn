import CombUnipotent.LeviExtension.PencilInducedZero
import CombUnipotent.LeviExtension.PencilInducedRight
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Induction on the source list proves the left pencil construction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Induction on the source list proves the left pencil construction. -/
theorem pencil_induced_left (ht : Typed κ W) (h : ∀ n : ℕ, (SYD.value W n).1 + (SYD.value W n).2 = (SYD.value U n).1 + (SYD.value U n).2) : ∃ Y : SYD, cols Y = cols U ∧ point Y = point W ∧ Typed κ Y := by
  revert ht h
  induction U generalizing κ W with
  | nil =>
      intro ht h
      refine ⟨([] : SYD), ?_, ?_, ?_⟩
      · rfl
      · apply pencil_induced_zero
        intro n
        simpa [SYD.value] using h n
      · trivial
  | cons a₀ us ih =>
      intro ht h
      have htail : ∀ n : ℕ, (SYD.value W.tail n).1 + (SYD.value W.tail n).2 =
          (SYD.value us n).1 + (SYD.value us n).2 := by
        exact pencil_induced_right h
      have hex : ∃ Y : SYD, cols Y = cols us ∧
          point Y = point W.tail ∧ Typed κ.dual Y := by
        apply ih
        · exact ht.tail
        · exact htail
      obtain ⟨Y₀, he, hp, hy⟩ := hex
      have hrows : rows Y₀ = rows us := by
        rw [← first_cols Y₀, he, first_cols us]
      have h0 : (hd W).1 + (hd W).2 = a₀.1 + a₀.2 := by
        have h' := h 0
        rw [value_zero W, value_zero (a₀ :: us)] at h'
        exact h'
      have hrowsw : rows (hd W :: Y₀) = rows (a₀ :: us) := by
        calc
          rows (hd W :: Y₀) = (hd W).1 + (hd W).2 + rows Y₀ := by
            simpa using rows_split (hd W :: Y₀)
          _ = a₀.1 + a₀.2 + rows us := by rw [h0, hrows]
          _ = rows (a₀ :: us) := by
            simpa using (rows_split (a₀ :: us)).symm
      refine ⟨hd W :: Y₀, ?_, ?_, ?_⟩
      · calc
          cols (hd W :: Y₀) = rows (hd W :: Y₀) :: cols Y₀ := by rfl
          _ = rows (a₀ :: us) :: cols us := by rw [hrowsw, he]
          _ = cols (a₀ :: us) := by rfl
      · apply point_eq.mpr
        intro i
        cases i with
        | zero =>
            calc
              SYD.value (hd W :: Y₀) 0 = hd W := by
                simpa using value_zero (hd W :: Y₀)
              _ = SYD.value W 0 := (value_zero W).symm
        | succ m =>
            calc
              SYD.value (hd W :: Y₀) (m + 1) = SYD.value Y₀ m := by
                simpa using value_succ (hd W :: Y₀) m
              _ = SYD.value W.tail m := (point_eq.mp hp) m
              _ = SYD.value W (m + 1) := (value_succ W m).symm
      · exact ⟨ht.head, hy⟩

end BMSZ.Theory.LeviExtension.Effective
