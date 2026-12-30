import CombUnipotent.Theory.JAMSPieceUnitary

/-! # The remaining positive-rank cases of the classical assertion -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Theory.UnitaryLift BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Counting.Roots (principalRows)
open DualPart (orbitDim)

theorem classical_finite_piece_iff {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G}
    (h : SpecialClassical s xs X) :
    FiniteDimensional ℂ X.V ↔ ClassicalFinitePiece s xs X := by
  exact (classical_finite_iff h).trans (classical_piece_iff h).symm

theorem classical_iff_infinite :
    ClassicalStatement ↔ ∀ (s : Signature), 0 < s.rank → ∀ (xs : DualPart) (X : Action
      (standardGroup s).G), SpecialClassical s xs X → ¬ FiniteDimensional ℂ X.V → Unitarizable X
      := by
  rw [classical_iff_positive_rank]
  constructor
  · intro h s hr xs X hX _
    exact h s hr xs X hX
  · intro h s hr xs X hX
    by_cases hf : FiniteDimensional ℂ X.V
    · exact classical_finite_unitary hX hf
    · exact h s hr xs X hX hf

theorem classical_iff_without_piece :
    ClassicalStatement ↔ ∀ (s : Signature), 0 < s.rank → ∀ (xs : DualPart) (X : Action
      (standardGroup s).G), SpecialClassical s xs X → ¬ ClassicalFinitePiece s xs X →
      Unitarizable X := by
  rw [classical_iff_positive_rank]
  constructor
  · intro h s hr xs X hX _
    exact h s hr xs X hX
  · intro h s hr xs X hX
    by_cases hp : ClassicalFinitePiece s xs X
    · exact classical_piece_unitary hX hp
    · exact h s hr xs X hX hp

theorem classical_infinite_iff {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G} (h
    : SpecialClassical s xs X) :
    ¬ FiniteDimensional ℂ X.V ↔ xs ≠ principalRows (s.dim / 2) (.classical s.kind) ∨ (s.kind =
      .M ∧ 0 < s.dim) := by
  rw [← classical_scalar_negative_iff h.1 h.2.1, ← not_le, classical_scalar_extremal h.1 h.2.1, classical_finite_iff h]

theorem classical_metaplectic_infinite {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) (hm : s.kind = .M) (hn : 0 < s.dim) :
    ¬ FiniteDimensional ℂ X.V := by
  intro hf
  exact classical_other_no_piece h (Or.inr ⟨hm, hn⟩) (classical_piece_of_finite h hf)

theorem classical_nonprincipal_infinite {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) (he : xs ≠ principalRows (s.dim / 2) (.classical s.kind)) :
    ¬ FiniteDimensional ℂ X.V := by
  intro hf
  exact classical_other_no_piece h (Or.inl he) (classical_piece_of_finite h hf)

theorem classical_other_rank_positive {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) (hc : xs ≠ principalRows (s.dim / 2) (.classical s.kind) ∨
    (s.kind = .M ∧ 0 < s.dim)) :
    0 < s.rank := by
  apply Nat.pos_of_ne_zero
  intro hz
  exact classical_other_no_piece h hc (classical_rank_zero_piece h hz)

theorem classical_scalar_finite_iff {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) :
    formScalar (family s.kind) s.dim (Neutral.values xs) = 0 ↔ FiniteDimensional ℂ X.V := by
  exact (classical_scalar_zero_iff h.1 h.2.1).trans (classical_finite_iff h).symm

end BMSZ.Theory.Paper.JAMS.Family
