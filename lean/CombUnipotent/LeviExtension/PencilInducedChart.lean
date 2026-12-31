import CombUnipotent.LeviExtension.PencilInducedBasis
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Identify the first induced row and apply pencil_induced_basis -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Identify the first induced row and apply pencil_induced_basis. -/
theorem pencil_induced_chart {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}
    (hu : rows Y ≤ k) (hc : c ∈ choices κ k Y) (ht : Typed κ F)
    (h : ∀ n : ℕ, (SYD.value F n).1 + (SYD.value F n).2 =
      (SYD.value (term κ k Y c) n).1 + (SYD.value (term κ k Y c) n).2) :
    SYD.value F 1 ∈ choices κ k Y := by
  have hvalue (X : SYD) : SYD.value X 1 = hd X.tail := by
    calc
      SYD.value X 1 = SYD.value X.tail 0 := SYD.value_succ X 0
      _ = hd X.tail := SYD.value_zero X.tail
  have hvalueF : SYD.value F 1 = hd F.tail := hvalue F
  have hvalueterm : SYD.value (term κ k Y c) 1 = c := by
    rw [hvalue (term κ k Y c)]
    unfold term
    unfold changeRows
    rw [if_pos hu]
    rfl
  have hsum : (hd F.tail).1 + (hd F.tail).2 = c.1 + c.2 := by
    have h1 := h 1
    rw [hvalueF, hvalueterm] at h1
    exact h1
  rw [hvalueF]
  exact pencil_induced_basis hu hc ht.tail.head hsum

end BMSZ.Theory.LeviExtension.Effective
