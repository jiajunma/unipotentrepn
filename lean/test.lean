import CombUnipotent.CountingProof.CorrespondenceB
import CombUnipotent.Analysis.NativeSmoothDouble

-- Dual partition [2] gives the empty left diagram and a one-box right diagram.
example : countPBP_B [2] = (2, 3, 1) := by decide
example : tripleSum (countPBP_B [2]) = 6 := by decide
example : tailCoeffs 1 = ((1, 2, 1), 0, 1, 1) := by decide

-- JAMS 7.4 and 7.11 at the smallest quaternionic split, k = 2 and κ = 0.
noncomputable section
namespace BMSZ.Analysis.ScalarSplitTests
open RootDensity ActualMargins Symplectic Sharp QuotientDual SectionTen.InductionStep
open SectionTen.InductionStep.ClassicalGroup Symplectic.Two

private def outerSig : Signature := ⟨.Dstar, 1, 1, rfl⟩
private def largeSig : Signature := ⟨.Dstar, 2, 2, rfl⟩
private def upper : Signature := ⟨.Cstar, 2, 0, rfl, rfl⟩
private def lower : Signature := ⟨.Cstar, 0, 0, rfl, rfl⟩
private theorem row : Split upper outerSig outerSig 0 := ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

-- At μ = −1 the first lift is allowed, but D + E = δ.
example : 0 < first upper outerSig (-1) ∧
    first upper outerSig (-1) + second upper outerSig outerSig = upper.kind.delta ∧
    ¬ upper.kind.nu upper.dim - outerSig.dim < exponent upper outerSig (-1) := by
  have hd := (row.lemma_7_11_first (-1)).mpr (by norm_num [upper])
  refine ⟨hd, ?_, fun h ↦ by simpa using (row.lemma_7_11_second hd).1.mp h⟩
  norm_num [upper, outerSig, first, second, Signature.dim, Kind.nu, Kind.delta, Kind.mult]

-- At μ = 0 the guaranteed exponent passes exactly the ordinary test.
example : upper.kind.nu upper.dim - outerSig.dim < exponent upper outerSig 0 ∧
    ¬ upper.kind.nu upper.dim + upper.kind.extra - outerSig.dim < exponent upper outerSig 0 := by
  have hd := (row.lemma_7_11_first 0).mpr (by norm_num [upper])
  rw [(row.lemma_7_11_second hd).1, (row.lemma_7_11_second hd).2]
  norm_num [upper]

private abbrev A := standardGroup outerSig
private def blocks :=
  Block.standardBlock outerSig outerSig largeSig ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩

-- At μ = 1 the same scalar input gives both levels on each row, including k − 2 = 0.
example (s : Signature) (hs : s = upper ∨ s = lower) :
    ∃ (P : SchrödingerPair (standardGroup s) A) (F : Doubling P blocks),
      F.SmoothOrders (unitRep A) (unitRep A) (LinearMap.mul ℂ ℂ) (unitOrder A.sig) 0 ∧
      F.SmoothOrders (unitRep A) (unitRep A) (LinearMap.mul ℂ ℂ) (unitOrder A.sig) s.kind.extra := by
  have b : Contragredient blocks.source (unitRep A) (unitRep A) (LinearMap.mul ℂ ℂ) :=
    ⟨scalar_cw blocks.source, scalar_cw blocks.source, unit_paired A⟩
  have ha : Appears s A.sig A.sig 2 0 := by
    rw [A, standardGroup_sig]
    rcases hs with rfl | rfl
    · exact Or.inl ⟨row, rfl⟩
    · exact Or.inr ⟨upper, row, rfl, rfl, rfl, rfl⟩
  have hμ : unitOrder A.sig = 1 := by norm_num [A, unitOrder, outerSig, Signature.dim, Kind.nu]
  have h : -(0 : ℝ) - 1 < unitOrder A.sig := by rw [hμ]; norm_num
  obtain ⟨P, F, ho, hx⟩ := blocks.all_summands_smooth b (unit_bounded A) h s ha
  refine ⟨P, F, ho, hx ?_⟩
  rcases hs with rfl | rfl
  · exact Or.inr (by rw [hμ]; norm_num [upper, strictExtra])
  · exact Or.inl rfl

end BMSZ.Analysis.ScalarSplitTests
end
