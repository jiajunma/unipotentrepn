import CombUnipotent.LeviExtension.PencilInducedEquation
import CombUnipotent.LeviExtension.PencilInducedSection
import CombUnipotent.LeviExtension.PencilInducedSingular
import CombUnipotent.LeviExtension.PencilInducedPair
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Construct the induced choice and compare all values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Construct the induced choice and compare all values. -/
theorem pencil_induced_witness (hy : Permitted κ k Y) (hg : k < rows Y → orthogonal κ = true ∧ rows Y = k + 1) (ht : Typed κ F) (hf : HasShape F (induceComplex κ k (cols Y))) (hr : ∀ n : ℕ, value Y n = value F (n + 2) + (if n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false then value F 0 else (0, 0))) (hs : exceptional (orthogonal κ) k (cols Y) = true → value F 0 = eqPair 1) : ∃ c ∈ choices κ k Y, point F = point (term κ k Y c) := by
  obtain ⟨c₀, hc₀⟩ := hy.nonempty
  have hsizes : ∀ n : ℕ, (SYD.value F n).1 + (SYD.value F n).2 =
      (SYD.value (term κ k Y c₀) n).1 + (SYD.value (term κ k Y c₀) n).2 := by
    intro n
    exact pencil_induced_pair (A := term κ k Y c₀) hf (hy.term_spec hc₀).2.2 n
  have hex : ∃ a ∈ choices κ k Y,
      SYD.value F 0 = SYD.value (term κ k Y a) 0 ∧
        SYD.value F 1 = SYD.value (term κ k Y a) 1 := by
    by_cases hu : rows Y ≤ k
    · exact pencil_induced_section hy hc₀ hu ht hsizes hs
    · exact pencil_induced_singular hy hc₀ (by omega) hg ht hsizes hr
  obtain ⟨a, ha, h₀, h₁⟩ := hex
  refine ⟨a, ha, ?_⟩
  apply point_eq.mpr
  intro i
  by_cases hi0 : i = 0
  · subst i
    exact h₀
  by_cases hi1 : i = 1
  · subst i
    exact h₁
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩
  let C : Signs :=
    if n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false
    then SYD.value F 0 else (0, 0)
  have hcorr :
      (if n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false
       then SYD.value (term κ k Y a) 0 else (0, 0)) = C := by
    by_cases hcond : n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false
    · simp [C, hcond, h₀]
    · simp [C, hcond]
  have hrn : SYD.value Y n = SYD.value F (n + 2) + C := hr n
  have hlim' : SYD.value (term κ k Y a) (n + 2) + C = SYD.value Y n := by
    rw [← hcorr]
    exact pencil_limit_normalized hy hg ha n
  have hsum : SYD.value F (n + 2) + C =
      SYD.value (term κ k Y a) (n + 2) + C := hrn.symm.trans hlim'.symm
  refine Prod.ext ?_ ?_
  · have h := congrArg (fun z : Signs => z.1) hsum
    change (SYD.value F (n + 2)).1 + C.1 =
      (SYD.value (term κ k Y a) (n + 2)).1 + C.1 at h
    omega
  · have h := congrArg (fun z : Signs => z.2) hsum
    change (SYD.value F (n + 2)).2 + C.2 =
      (SYD.value (term κ k Y a) (n + 2)).2 + C.2 at h
    omega

end BMSZ.Theory.LeviExtension.Effective
