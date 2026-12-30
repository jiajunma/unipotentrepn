import CombUnipotent.Theory.JAMSPieceCharacter

/-! # The finite-dimensional part of the six classical statements -/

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

theorem classical_any_piece_iff {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G} (h
    : SpecialClassical s xs X) {b : BasisAt s} (hb : Adapted b) {d : (family s.kind).U s.dim →ₐ[ℂ]
    Module.End ℂ X.V} (ht : Differentiates (classicalMatrix b) X d) :
    FormFinitePiece d ↔ ClassicalFinitePiece s xs X := by
  letI : Nontrivial X.V := h.2.2.2.1.1
  have hk := classical_killed_each_derivative h hb ht
  exact (classical_module_piece_iff h.1 h.2.1 hk).trans
    (Iff.intro (classical_parameter_piece h) (classical_special_parameter h))

theorem classical_any_trivial_iff {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G}
    (h : SpecialClassical s xs X) {b : BasisAt s} (hb : Adapted b) {d : (family s.kind).U s.dim
    →ₐ[ℂ] Module.End ℂ X.V} (ht : Differentiates (classicalMatrix b) X d) :
    (∀ x : (family s.kind).Lie s.dim, d (ι ℂ x) = 0) ↔ FiniteDimensional ℂ X.V := by
  letI : Nontrivial X.V := h.2.2.2.1.1
  have hk := classical_killed_each_derivative h hb ht
  exact ⟨fun hz => classical_parameter_finite h ((classical_generator_iff h.1 h.2.1 hk).mp hz),
    fun hf => classical_special_finite_character h hb ht hf⟩

theorem classical_finite_iff {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G} (h :
    SpecialClassical s xs X) :
    FiniteDimensional ℂ X.V ↔ xs = principalRows (s.dim / 2) (.classical s.kind) ∧ (s.kind ≠ .M
      ∨ s.dim = 0) := by
  exact ⟨fun hf ↦ classical_special_parameter h (classical_piece_of_finite h hf), classical_parameter_finite h⟩

theorem classical_finite_unitary {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G}
    (h : SpecialClassical s xs X) (hf : FiniteDimensional ℂ X.V) :
    Unitarizable X := by
  exact classical_parameter_unitary h (classical_special_parameter h (classical_piece_of_finite h hf))

theorem classical_other_no_module_piece {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type}
    [AddCommGroup V] [Module ℂ V] {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V} (hk : Killed
    (Neutral.values xs) d) (hc : xs ≠ principalRows (s.dim / 2) (.classical s.kind) ∨ (s.kind = .M
    ∧ 0 < s.dim)) :
    ¬ FormFinitePiece d := by
  intro hp
  obtain ⟨he, hm⟩ := classical_piece_parameter ho hd hk hp
  rcases hc with hn | ⟨hM, hpos⟩
  · exact hn he
  · rcases hm with hn | hzero
    · exact hn hM
    · exact hpos.ne' hzero

theorem classical_other_no_piece {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G}
    (h : SpecialClassical s xs X) (hc : xs ≠ principalRows (s.dim / 2) (.classical s.kind) ∨
    (s.kind = .M ∧ 0 < s.dim)) :
    ¬ ClassicalFinitePiece s xs X := by
  intro hp
  obtain ⟨he, hm⟩ := classical_special_parameter h hp
  rcases hc with hn | ⟨hM, hd⟩
  · exact hn he
  · rcases hm with hn | hzero
    · exact hn hM
    · exact hd.ne' hzero

theorem classical_piece_iff {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G} (h :
    SpecialClassical s xs X) :
    ClassicalFinitePiece s xs X ↔ xs = principalRows (s.dim / 2) (.classical s.kind) ∧ (s.kind ≠
      .M ∨ s.dim = 0) := by
  exact ⟨classical_special_parameter h, classical_parameter_piece h⟩

theorem classical_piece_unitary {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G} (h
    : SpecialClassical s xs X) (hp : ClassicalFinitePiece s xs X) :
    Unitarizable X := by
  exact classical_parameter_unitary h (classical_special_parameter h hp)

theorem classical_rank_zero_trivial {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) (hr : s.rank = 0) {b : BasisAt s} (hb : Adapted b) {d :
    (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V} (ht : Differentiates (classicalMatrix b) X d) :
    ∀ x : (family s.kind).Lie s.dim, d (ι ℂ x) = 0 := by
  exact classical_special_finite_character h hb ht (compact_classical_finite s hr xs X h)

end BMSZ.Theory.Paper.JAMS.Family
