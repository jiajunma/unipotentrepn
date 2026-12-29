import CombUnipotent.Theory.JAMSAxisSpectrum

/-! # The half-neutral element with the symplectic trace normalization -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit DualPart
open Module

theorem neutral_half_trace {f : Family} {n : ℕ} (hc : classicalSize f n) (l : List ℤ) (H :
    matrixDiagonal f n) :
    (2 : ℂ)⁻¹ * Matrix.trace (((2 : ℂ)⁻¹ • (neutralAxis f n l).val.val) * H.val.val) =
      neutralFunctional f n l H := by
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, neutral_full_trace hc l H]
  ring

theorem metaplectic_half_trace {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (hm : s.kind = .M) (H :
    matrixDiagonal (family s.kind) s.dim) :
    (List.ofFn (axisEntry s.dim (Neutral.values xs))).Perm (xs.flatMap Neutral.spectrum) ∧ (2 :
      ℂ)⁻¹ * Matrix.trace (((2 : ℂ)⁻¹ • (neutralAxis (family s.kind) s.dim (Neutral.values
      xs)).val.val) * H.val.val) = neutralFunctional (family s.kind) s.dim (Neutral.values xs) H
      := by
  refine ⟨metaplectic_axis_spectrum ho hd hm, ?_⟩
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    neutral_full_trace (signature_classicalSize s) (Neutral.values xs) H]
  ring

end BMSZ.Theory.Paper.JAMS.Family
