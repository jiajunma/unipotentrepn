import CombUnipotent.LeviExtension.PencilInducedNegative
import CombUnipotent.LeviExtension.PencilInducedCenter
import CombUnipotent.LeviExtension.PencilInducedChart
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The second entry of F supplies the required term -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The second entry of F supplies the required term. -/
theorem pencil_induced_section (hy : Permitted κ k Y) (hc : c ∈ choices κ k Y) (hu : rows Y ≤ k) (ht : Typed κ F) (h : ∀ n : ℕ, (value F n).1 + (value F n).2 = (value (term κ k Y c) n).1 + (value (term κ k Y c) n).2) (hs : exceptional (orthogonal κ) k (cols Y) = true → value F 0 = eqPair 1) : ∃ a ∈ choices κ k Y, value F 0 = value (term κ k Y a) 0 ∧ value F 1 = value (term κ k Y a) 1 := by
  have ha : SYD.value F 1 ∈ choices κ k Y :=
    pencil_induced_chart hu hc ht h
  have hval (d : Signs) : SYD.value (term κ k Y d) 1 = d := by
    calc
      SYD.value (term κ k Y d) 1 =
          SYD.value ((term κ k Y d).tail) 0 :=
        value_succ (term κ k Y d) 0
      _ = hd ((term κ k Y d).tail) :=
        value_zero ((term κ k Y d).tail)
      _ = d := by
        have ht : (term κ k Y d).tail =
            d :: (hd Y - (0, 0)) :: Y.tail := by
          simp only [term, changeRows, if_pos hu] <;> rfl
        rw [ht]
        rfl
  refine ⟨SYD.value F 1, ha, ?_, ?_⟩
  · by_cases he : exceptional (orthogonal κ) k (cols Y) = true
    · exact (hs he).trans (pencil_induced_center hy ha hu he).symm
    · have he' : exceptional (orthogonal κ) k (cols Y) = false := by
        cases hE : exceptional (orthogonal κ) k (cols Y) with
        | false => rfl
        | true => exact (he hE).elim
      have hzeroC := pencil_induced_negative (c := c) hy hu he'
      have hsum0 :
          (SYD.value F 0).1 + (SYD.value F 0).2 = 0 := by
        calc
          (SYD.value F 0).1 + (SYD.value F 0).2 =
              (SYD.value (term κ k Y c) 0).1 +
                (SYD.value (term κ k Y c) 0).2 := h 0
          _ = 0 := by
            rw [hzeroC]
            rfl
      have hp1 : (SYD.value F 0).1 = 0 := by omega
      have hp2 : (SYD.value F 0).2 = 0 := by omega
      have hFzero : SYD.value F 0 = (0, 0) := by
        apply Prod.ext
        · exact hp1
        · exact hp2
      have hzeroChosen :=
        pencil_induced_negative (c := SYD.value F 1) hy hu he'
      exact hFzero.trans hzeroChosen.symm
  · exact (hval (SYD.value F 1)).symm

end BMSZ.Theory.LeviExtension.Effective
