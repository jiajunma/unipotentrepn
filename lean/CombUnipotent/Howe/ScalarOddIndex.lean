import CombUnipotent.Theory.SiegelSymTwistParameters

/-! # Parity of the genuine compact index -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open BMSZ.Analysis.Symplectic BMSZ.Analysis.Symplectic.Two
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open BMSZ.Theory.SiegelSymGeometry BMSZ.Theory.SiegelSymGeometry.GradeBasis
open BMSZ.Theory.SiegelSeed

/-- The negative difference of the intermediate grades is odd for type B. -/
theorem index_odd {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    (F : Family A U R s xs q) (k : Cases s xs)
    (hb : s = .B) :
  (-(((F.S k).sig.p : ℤ) - (F.S k).sig.q)) % 2 = 1 := by
  have h := (F.S k).sig.valid
  rw [(F.kind k).trans hb] at h
  change ((F.S k).sig.p + (F.S k).sig.q) % 2 = 1 at h
  omega

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
