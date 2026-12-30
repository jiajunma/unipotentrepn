import CombUnipotent.Howe.ScalarSkewEven
import CombUnipotent.Howe.ScalarRanks
import CombUnipotent.Howe.ScalarTube
import CombUnipotent.Howe.ChainsOfBound

/-! # Both chain conditions in the quaternionic symplectic row -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

set_option maxHeartbeats 1800000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ψ ξ : u.frame.native.large →* ℂ} {L : Sections R}

/-- The skew model applies to each realization, on exactly the given plane. -/
theorem skew_natural (b : ScalarSection u ψ L) (hc : s = .Cstar)
    (hψ : u.frame.native.Natural ψ) (pos : 0 < R.sig.dim) :
    SiegelResidual.AtMost L.τ (R.sig.p+1) := by
  have ev : R.sig.p % 2 = 0 := by
    rw [(ambient_grades F k).1]
    exact skew_even F k hc
  obtain ⟨n, dim⟩ : ∃ n : ℕ, R.sig.p = 2*n := ⟨R.sig.p / 2, by omega⟩
  obtain ⟨e⟩ := skew_basis F k hc dim
  have hn : SiegelGraph.Model.Normalized b n := quaternion_power (.inl hc) hψ pos dim
  rw [dim]
  exact skew_bound b hc hψ e hn

/-- The C-star case of the scalar constructor for both choices of character. -/
theorem skew_chains (b : ScalarSection u ξ L) (hc : s = .Cstar)
    (hψ : u.frame.native.Natural ψ) (c : ξ = ψ ∨ ξ = reciprocal ψ) :
    ACC L.τ ∧ WellFounded ((· < ·) : Invariant L.τ → _ → Prop) := by
  rcases Nat.eq_zero_or_pos R.sig.dim with h|h
  · exact empty_chains b h
  exact chains_of_natural b hψ c fun {_} S ↦
    SiegelResidual.chains_of_bound (skew_natural S hc hψ h)

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
