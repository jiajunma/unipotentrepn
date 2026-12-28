import CombUnipotent.Theory.GoodIntegralOscillatorOrdinarySplit
import CombUnipotent.Theory.SiegelBoundaryUpper

/-! # The untwisted flag and its exact Haar multiplier at the unitary parameter -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalGroup.Family

open SiegelSeed SiegelBoundary SiegelDistribution
open Analysis.OpenCell.Compact Diagonal.Forms
open StarExact.IntegralTests
open scoped NNReal ENNReal
attribute [local instance] dk_inv dk_left locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

namespace OrdinaryFlag
variable (P : SiegelProblem)

def Linear (s : Kind) := ¬(s = .Cstar ∨ s = .Dstar)

theorem parameter_zero (hs : Linear P.s) : parameter P.s = 0 := by
  cases he : P.s <;> simp [Linear,he,parameter] at hs ⊢

theorem flag (hs : Linear P.s) {ψ : (plane P).large →* ℂ} (hp : (plane P).Natural ψ) :
    Flag P.R ((plane P).char ψ) := by
  refine ⟨(plane P).closed_large,(plane P).decompose,(plane P).char_cont hp.continuous,?_⟩
  intro dp _ t f hf
  have he : ‖(plane P).char (reciprocal ψ) t‖₊ = ‖(plane P).char ψ t‖₊ := by
    apply NNReal.eq
    change ‖(plane P).char (reciprocal ψ) t‖ = ‖(plane P).char ψ t‖
    rw [SiegelCharacter.dual_weight _ P.setup (Submodule.zero_mem _) hp,
      SiegelCharacter.weight _ P.setup (Submodule.zero_mem _) hp,
      parameter_zero P hs,mul_zero,sub_zero]
  rw [(plane P).haar dp ψ t f hf,nnNorm_mul,he,pow_two]

theorem boundary (j : Cases P.s P.xs) :
    ∃ ψ, (plane P).Natural ψ ∧ Nonempty (SiegelFrobenius.Distribution
      (P.family.d j) (UnitaryCharacter.trivial _) ((plane P).char ψ)) := by
  obtain ⟨ψ,hψ,he⟩ := SiegelBoundary.natural P j
  refine ⟨ψ,hψ,?_⟩
  apply SiegelDistribution.distribution _ _ (SiegelVacuum.upper P.setup j P.family)
    (P.family.phase j)
  intro t
  change (1 * SiegelSeed.phase _ _ _) * _ = _
  rw [one_mul,SiegelVacuum.size P.setup j P.family]
  exact (he t |>.trans (congrArg (SiegelBoundary.row (SiegelBoundary.plane P) j t * ·)
    (congrArg Complex.ofReal (SiegelCharacter.weight _ P.setup (Submodule.zero_mem _) hψ t)))).symm

end OrdinaryFlag
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
