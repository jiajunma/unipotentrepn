import CombUnipotent.Theory.JAMSPieceCriterion

/-! # The parameter, the weight and the action of Lie generators -/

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

theorem classical_generator_iff {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type} [AddCommGroup V] [Module
    ℂ V] [Nontrivial V] {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V} (hk : Killed
    (Neutral.values xs) d) :
    (∀ x : (family s.kind).Lie s.dim, d (ι ℂ x) = 0) ↔ xs = principalRows (s.dim / 2)
      (.classical s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0) := by
  constructor
  · intro hz
    exact classical_piece_parameter ho hd hk (form_piece_of_zero hz)
  · intro hc
    exact (classical_zero_weight_action ho hd (classical_parameter_weight_zero hc) d).mp hk

theorem classical_module_piece_iff {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type}
    [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V}
    (hk : Killed (Neutral.values xs) d) :
    FormFinitePiece d ↔ xs = principalRows (s.dim / 2) (.classical s.kind) ∧ (s.kind ≠ .M ∨
      s.dim = 0) := by
  refine ⟨classical_piece_parameter ho hd hk, ?_⟩
  intro hc
  exact classical_zero_weight_piece ho hd (classical_parameter_weight_zero hc) hk

theorem classical_other_bijective {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type} [AddCommGroup V] [Module
    ℂ V] {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V} (hk : Killed (Neutral.values xs) d) (hc
    : xs ≠ principalRows (s.dim / 2) (.classical s.kind) ∨ (s.kind = .M ∧ 0 < s.dim)) :
    Function.Bijective (d (formQuadratic (signature_classicalSize s))) := by
  exact ⟨classical_other_quadratic_injective ho hd hk hc, classical_other_quadratic_surjective ho hd hk hc⟩

theorem classical_parameter_piece {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G}
    (h : SpecialClassical s xs X) (hc : xs = principalRows (s.dim / 2) (.classical s.kind) ∧
    (s.kind ≠ .M ∨ s.dim = 0)) :
    ClassicalFinitePiece s xs X := by exact classical_piece_of_finite h (classical_parameter_finite h hc)

theorem classical_plane_unitary {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G} (h
    : SpecialClassical s xs X) (hf : family s.kind = .orthogonal) (hn : s.dim = 2) :
    Unitarizable X := by exact classical_parameter_unitary h (classical_orthogonal_plane h.1 h.2.1 hf hn)

theorem classical_rank_zero_parameter {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) (hr : s.rank = 0) :
    xs = principalRows (s.dim / 2) (.classical s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0) := by
  obtain ⟨_, _, _, _, hk, hp⟩ := classical_rank_zero_piece h hr
  exact classical_piece_parameter h.1 h.2.1 hk hp

theorem classical_special_finite_character {s : Signature} {xs : DualPart} {X : Action
    (standardGroup s).G} (h : SpecialClassical s xs X) {b : BasisAt s} (hb : Adapted b) {d :
    (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V} (ht : Differentiates (classicalMatrix b) X d)
    (hf : FiniteDimensional ℂ X.V) :
    ∀ x : (family s.kind).Lie s.dim, d (ι ℂ x) = 0 := by
  obtain ⟨hk, hp⟩ := classical_finite_each_piece h hf hb ht
  have hw := classical_parameter_weight_zero (classical_piece_parameter h.1 h.2.1 hk hp)
  exact (classical_zero_weight_action h.1 h.2.1 hw d).mp hk

theorem classical_special_parameter {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) (hp : ClassicalFinitePiece s xs X) :
    xs = principalRows (s.dim / 2) (.classical s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0) := by
  obtain ⟨_, d, _, _, hk, hs⟩ := hp
  exact classical_piece_parameter h.1 h.2.1 hk hs

theorem classical_weight_iff {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G} (h :
    SpecialClassical s xs X) :
    (∀ x : (family s.kind).Lie s.dim, Family.weight (Neutral.values xs) x = 0) ↔ xs =
      principalRows (s.dim / 2) (.classical s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0) := by
  refine ⟨?_, classical_parameter_weight_zero⟩
  intro hw
  obtain ⟨ho, hd, _, hs, _, _, d, _, _, hk⟩ := h
  letI : Nontrivial X.V := hs.1
  exact classical_piece_parameter ho hd hk (classical_zero_weight_piece ho hd hw hk)

end BMSZ.Theory.Paper.JAMS.Family
