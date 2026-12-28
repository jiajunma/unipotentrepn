import CombUnipotent.Analysis.OpenCellRallisSections

/-! # Principal series factors on the actual Siegel parabolic -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

/-- The two characters in Lemma 7.9(a), or the single character in
(b) and (c). The quotient in (d) has its own signature set. -/
abbrev Characters (s : Kind) := Fin (if s = .B ∨ s = .D then 2 else 1)

theorem characters_card (s : Kind) :
    (Fintype.card (Characters s) : ℤ) = doubleFactor s := by
  cases s <;> simp [Characters,doubleFactor]

abbrev Lower (xs : DualPart) := ↥(signatures .Cstar (xs.sum - 2))

/-- All and only the even signatures of the residual dimension occur.
This includes the zero signature when the original dimension is two. -/
theorem lower_signatures (n : Signs) :
    n ∈ signatures .Cstar (xs.sum - 2) ↔ n.1 + n.2 = xs.sum - 2 ∧ bothEven n := by
  simp [quaternionic]

/-- The actual scalar factors of (7.21) for one family of oscillator
diagrams. The chosen parabolic and all its characters are fixed before
any preceding representation is supplied. -/
structure SiegelFactors (F : Family A U R s xs q) where
  k : Cases s xs
  chart : F.Coordinates k
  ψ : Characters s → chart.frame.native.large →* ℂ
  natural : ∀ i, chart.frame.native.Natural (ψ i)
  distinct : Function.Injective ψ
  series : Characters s → Sections R
  normalized : ∀ i, ScalarSection chart (ψ i) (series i)

namespace SiegelFactors

variable (P : F.SiegelFactors)

theorem all_single (h : s ≠ .B) (h' : s ≠ .D) (i : Characters s)
    {ψ : P.chart.frame.native.large →* ℂ} (ha : P.chart.frame.native.Natural ψ) :
    ψ = P.ψ i :=
  (P.chart.frame.native.natural_unique h h').unique ha (P.natural i)

theorem two (h : s = .B ∨ s = .D) : ∃ i j, P.ψ i ≠ P.ψ j := by
  have hf : 1 < (if s = .B ∨ s = .D then 2 else 1 : ℕ) := by simp [h]
  exact ⟨⟨0,by omega⟩,⟨1,hf⟩,fun e ↦ by
    have := congrArg Fin.val (P.distinct e)
    exact Nat.zero_ne_one this⟩

end SiegelFactors

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
