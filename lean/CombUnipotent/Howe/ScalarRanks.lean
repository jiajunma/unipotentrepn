import CombUnipotent.Howe.ScalarParameters
import CombUnipotent.Howe.NaturalReduction

/-! # Scalar sections on a split space without a prescribed descent -/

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

/-- Equality of the grades does not require orbit support. -/
theorem split (F : Family A U R s xs q) (k : Cases s xs) : R.sig.p = R.sig.q := by
  obtain ⟨hp,hq⟩ := ambient_grades F k
  exact hp.trans hq.symm

/-- Select the target using the signature of this family. -/
theorem kind (F : Family A U R s xs q) (k : Cases s xs) : R.sig.kind = SiegelLength.target s :=
  ambient_kind F k (split F k)

/-- The actual exponent in all six rows, with no size condition on the partition. -/
theorem exponent (F : Family A U R s xs q) (k : Cases s xs) :
    NativePlane.power R.sig + parameter s =
      if s = .B ∨ s = .D then ((R.sig.p : ℝ) + 1) / 2
      else if s = .C ∨ s = .M then ((R.sig.p : ℝ) - 1) / 2 else (R.sig.p : ℝ) / 2 :=
  ambient_exponent (split F k) (kind F k)

/-- At dimension zero, evaluation puts all the section vectors in a single complex line. -/
theorem empty_chains (b : ScalarSection u ξ L) (zero : R.sig.dim = 0) :
    ACC L.τ ∧ WellFounded ((· < ·) : Invariant L.τ → _ → Prop) := by
  let e := ((ContinuousMap.evalCLM ℂ (1 : R.native.K)).comp b.compact).toLinearMap
  letI : FiniteDimensional ℂ L.X := FiniteDimensional.of_injective e (empty_evaluation b zero)
  let f := fun M : Invariant L.τ ↦ M.val
  exact ⟨InvImage.wf f (wellFounded_gt (α := Submodule ℂ L.X)),
    InvImage.wf f (wellFounded_lt (α := Submodule ℂ L.X))⟩

/-- On either quaternionic row the scalar is the positive integral power of the absolute determinant. -/
theorem quaternion_power (h : s = .Cstar ∨ s = .Dstar)
    (hψ : u.frame.native.Natural ψ) (pos : 0 < R.sig.dim)
    {n : ℕ} (dim : R.sig.p = 2*n) (t : u.frame.native.large) :
    u.frame.native.char ψ t = ((‖SiegelCharacter.determinant u.frame.native t‖ ^ n : ℝ) : ℂ) := by
  have e : NativePlane.power R.sig + parameter s = (n : ℝ) := by
    rw [exponent F k, dim]
    rcases h with h|h <;> rw [h] <;> norm_num <;> ring
  rw [SiegelCharacter.scalar_is_real _ (SiegelCharacter.quaternion_real _ h hψ t),
    natural_weight hψ pos, e, Real.rpow_natCast]

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
