import CombUnipotent.AC.Positive

/-! # Positive projection on one base orbit of the stabilizer group
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Cayley.KS BMSZ.Analysis.SectionTen.Moment.Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] (U : α → Subgroup G) (r : G → ι → ℂ)

theorem choose_orbit (i : α) :
  ∃ P : (Stabilizer.bundles U r).K →+ (Stabilizer.bundles U r).K, Monotone P ∧
    ∀ A : Stabilizer.Entry U r, P ((Stabilizer.bundles U r).bundle A) =
        if A.base = i then (Stabilizer.bundles U r).bundle A else 0 := by
  refine Joint.positive (B := Stabilizer.bundles U r) (C := Stabilizer.bundles U r)
    (fun A : Stabilizer.Entry U r =>
      if A.base = i then (Stabilizer.bundles U r).bundle A else 0) ?_ ?_
  · intro A
    split
    · exact Stabilizer.bundle_nonneg A
    · exact le_rfl
  · intro A D E h
    obtain ⟨hAD, hDE⟩ := (Stabilizer.bundles U r).same h
    change (A : Stabilizer.Entry U r).base = (D : Stabilizer.Entry U r).base at hAD
    change (D : Stabilizer.Entry U r).base = (E : Stabilizer.Entry U r).base at hDE
    by_cases hd : (D : Stabilizer.Entry U r).base = i
    · simpa only [hAD, ← hDE, if_pos hd] using
        (Stabilizer.bundles U r).bundle_add (i := A) (j := D) (k := E) h
    · simp only [hAD, ← hDE, if_neg hd, zero_add]

end BMSZ.AC.Rees
