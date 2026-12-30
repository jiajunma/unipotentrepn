import CombUnipotent.Howe.VacuumSheets

/-! # Both vacuum squares on a classical dual pair -/

noncomputable section
namespace BMSZ.AC
open Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer Cycle.Stabilizer.SquareRoot

variable {S A : ClassicalGroup}

theorem Native.squares (hd : A.sig.kind = S.sig.kind.dual) (h : S.space.IsHoweDual A.space) :
    VacuumSquares (ClassicalLift.source S A) (ClassicalLift.target S A)
      A.space.gradingSignature S.space.gradingSignature := by
  have hb : Graded.Realizes S.space S.sig.kind := by
    rw [Graded.Realizes,S.native.matched.d,S.native.matched.eps,
      Analysis.Polar.Lie.sign,Analysis.Polar.Lie.grading,Analysis.Polar.Lie.diagonal]
    cases S.sig.kind <;> exact ⟨rfl,rfl⟩
  have hz (T : ClassicalGroup) :
      Analysis.RootDensity.Valid T.sig.kind T.space.gradingSignature.1 T.space.gradingSignature.2 := by
    rw [T.native.matched.signature]
    exact T.sig.valid
  have he (T : ClassicalGroup) :
      Two.imbalance T.sig = (T.space.gradingSignature.1 : ℤ) - T.space.gradingSignature.2 := by
    rw [T.native.matched.signature]
    rfl
  have hw := hz A
  rw [hd] at hw
  unfold ClassicalLift.source FamilyBounds.src ClassicalLift.target FamilyBounds.tgt
  rw [hd,he S,he A]
  exact (Homogeneous.theta_vacua h hb hw (hz S)).squares h hb hw (hz S)

end BMSZ.AC
