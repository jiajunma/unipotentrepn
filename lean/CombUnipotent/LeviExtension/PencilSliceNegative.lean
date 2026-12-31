import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # In the strict negative slice, the collapsed expression simplifies to k + (first xs - k) -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- In the strict negative slice, the collapsed expression simplifies to k + (first xs - k). -/
theorem pencil_slice_negative (hu : k < first xs) (ho : o = true) : (collapsed o k (first xs)).c + (if exceptional o k xs = false then (collapsed o k (first xs)).a - (collapsed o k (first xs)).b else 0) = first xs := by
  have h : ¬ first xs ≤ k := not_le.mpr hu
  have hc : collapsed o k (first xs) = ⟨first xs, k, k⟩ := by
    simp [collapsed, h, ho]
  have he : exceptional o k xs = false := by
    simp [exceptional, h, ho]
  rw [hc, he, if_pos rfl]
  change k + (first xs - k) = first xs
  omega

end BMSZ.Theory.LeviExtension.Effective
