import CombUnipotent.Theory.SiegelCharacterPairing
import CombUnipotent.Theory.GoodIntegralCompactSeed
import CombUnipotent.Theory.GoodIntegralOscillatorCWGroup
import CombUnipotent.Analysis.OpenCellCompactScalarSource

/-! # The normalized compact pairing with the reciprocal induction first -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Analysis.SectionTen BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.QuotientDual BMSZ.Analysis.StarExact MeasureTheory
open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open scoped Classical ComplexConjugate
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open
open BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
set_option maxHeartbeats 2500000

/-- A compact source for arbitrary full realizations. Only the restriction of the character to the compact stabilizer is unitary. -/
theorem reciprocal_source {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L L' : Sections R}
    (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L')
    (hψ : Continuous ψ) :
  ∃ M : Pairing L'.X L.X, CompactSource R.dk R.native.K.subtype L'.τ L.τ M := by
  let M := (scalar_pair T.compact S.compact).form R.dk
  refine ⟨M, scalar_source (dk := R.dk) (i := R.native.K.subtype)
    (B := M) (l := T.compact) (r := S.compact) (π := L'.τ) (σ := L.τ)
    (fun _ _ ↦ rfl) T.inj S.inj ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine T.full.opposite S.full Extension.conjugate_set ?_
    intro s
    rw [Directional.compact_reciprocal (u := u) hψ s, Complex.conj_conj]
  · exact S.full.opposite T.full Extension.conjugate_set
      (Directional.compact_reciprocal (u := u) hψ)
  · intro g x y
    simpa only [inv_inv, mul_comm] using (SiegelCharacter.adjoint S T hψ g⁻¹ y x).symm
  · exact fun k x ↦ T.translate x k
  · exact fun x ↦ (CW.Images.scalar_strong T
      (show Continuous (reciprocal ψ) from hψ.comp continuous_inv) x).comp continuous_subtypeVal
  · exact fun x ↦ (CW.Images.scalar_strong S hψ x).comp continuous_subtypeVal
  · intro x
    rw [map_one, map_one]
    rfl

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
