import CombUnipotent.Theory.GoodIntegralOscillatorTubeComplete

/-! # Skew matrix coordinates on the original inducing plane -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical
open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open Fischer Fischer.Skew

/-- Choose an orthonormal basis with two copies of each index in the positive grade. -/
theorem skew_basis {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    (F : Family A U R s xs q) (k : Cases s xs)
    (hc : s = .Cstar) {n : ℕ} (dim : R.sig.p = 2*n) :
  Nonempty (Tube.GradeBasis R n) := by
  have hd : R.space.gradingSignature.1 = 2 * n := by
    rw [R.native.matched.signature]
    exact dim
  have hv : Fintype.card (Fischer.Skew.Point (Fin n)) ≤ Module.finrank ℂ (Polar.Regular.Plus R.space) := by
    change _ ≤ R.space.gradingSignature.1
    simp [hd, Fischer.Skew.Point, Nat.mul_comm]
  obtain ⟨e, h₀, he⟩ := Polar.Regular.choose_plus R.space hv
  refine ⟨⟨?_, SiegelCircle.grading F hc k, hd, e, fun i ↦ Polar.Regular.plus _ (h₀ i), he⟩⟩
  rw [R.native.matched.eps, Polar.Lie.sign, Polar.Lie.diagonal, SiegelRankOne.large hc k F] <;> rfl

/-- Compact congruences and the lifted arcs give a bound for the specified section. -/
theorem skew_bound {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections R} (B : ScalarSection u ψ L)
    (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)
    {n : ℕ} (e : Tube.GradeBasis R n) (norm : SiegelGraph.Model.Normalized B n) :
  SiegelResidual.AtMost L.τ (2*n+1) := by
  let D := e.picture B hc hψ
  let E : D.Adapted := e.adapted D (e.polynomial_coordinates B hc hψ)
  let h := e.standard u
  have arcs : D.Arcs := fun i c ↦
    ⟨E.arc (E.realize h (F.phase k).large i c) hc norm⟩
  exact Tube.length
    (D.compactModel hψ (e.compactTypes B hc hψ) (E.congruences h) arcs) hψ

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
