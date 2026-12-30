import CombUnipotent.Theory.JAMSFiniteTypeAOperators

/-! # Compact images at a single row and in the small ranks -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.UnitaryLift
open BMSZ.Theory.InducedUnitary BMSZ.Theory.Paper.JAMS.Elimination
open BMSZ.Theory.Paper.JAMS.PolarPath

theorem matrix_single_row_finite {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type}
    [NormedDivisionRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R] [CompactSpace
    (_root_.unitary R)] [SecondCountableTopology (_root_.unitary R)] {n : ℕ} {m : GL ι R → Mat n}
    {xs : DualPart} {X : Action (GL ι R)} (h : SpecialA m xs X) (hn : ∀ a : R, ‖a‖ = 1 → a ∈
    _root_.unitary R) (hl : xs.length ≤ 1) :
    FiniteDimensional ℂ X.V := by
  obtain ⟨d, hd, hz⟩ := single_row_differential h hl
  refine type_a_compact_finite h (diagonalPhase R) (Elimination.phase_continuous R) ?_
  intro g
  exact zero_differential_phase h hn hd hz (zero_differential_shear h hd hz) g

theorem quaternion_rank_one_finite {xs : DualPart} {X : Action (QuaternionGL 1)} (h : SpecialA
    quaternionMatrix xs X) :
    FiniteDimensional ℂ X.V := by
  exact type_a_compact_finite h (SplitCenter.phase (Quaternion ℝ))
    (SplitCenter.phase_continuous (Quaternion ℝ))
    (rank_one_phase_image h SplitCenter.unitary_of_quaternion_norm (quaternion_scalar h))

theorem type_a_finite_derivative {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {xs : DualPart} {X : Action G} (h : SpecialA m xs X) (hf : FiniteDimensional ℂ X.V) {d :
    Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hk : Killed (linearValues xs) d) :
    ∀ x : Family.linear.Lie n, d (ι ℂ x) = 0 := by
  obtain ⟨_, _, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  letI : Nontrivial X.V := h.2.1.1
  exact (single_row_killed_iff hs (type_a_finite_parameter h hf) d).mp hk

theorem type_a_finite_trivial_paths {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat
    n} {xs : DualPart} {X : Action G} (h : SpecialA m xs X) (hf : FiniteDimensional ℂ X.V) (c : ℝ →
    G) (hc : OpenCell.Compact.Direction c) :
    ∀ t, X.act (c t) = 1 := by
  intro t
  exact single_row_direction h (type_a_finite_parameter h hf) c hc t

theorem type_a_single_piece_each {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {xs : DualPart} {X : Action G} (h : SpecialA m xs X) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ
    X.V} (hk : Killed (linearValues xs) d) :
    FinitePiece d ↔ SpecialPiece m xs X := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  letI : Nontrivial X.V := h.2.1.1
  exact (finite_piece_iff hs hp hk).trans (special_piece_iff h).symm

theorem type_a_zero_iff_single {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {xs : DualPart} {X : Action G} (h : SpecialA m xs X) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ
    X.V} (hk : Killed (linearValues xs) d) :
    (∀ x : Family.linear.Lie n, d (ι ℂ x) = 0) ↔ xs.length ≤ 1 := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  letI : Nontrivial X.V := h.2.1.1
  constructor
  · intro hz
    by_contra! hl
    obtain ⟨x, hx⟩ := type_a_multirow_generator hs hp (by omega) hk
    exact hx (hz x)
  · intro hl
    exact (single_row_killed_iff hs hl d).mp hk

theorem type_a_zero_or_nonzero {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {xs : DualPart} {X : Action G} (h : SpecialA m xs X) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ
    X.V} (hk : Killed (linearValues xs) d) :
    (∃ x : Family.linear.Lie n, d (ι ℂ x) ≠ 0) ↔ 2 ≤ xs.length := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  letI : Nontrivial X.V := h.2.1.1
  refine ⟨?_, fun hl => type_a_multirow_generator hs hp hl hk⟩
  rintro ⟨x, hx⟩
  by_contra hl
  exact hx ((single_row_killed_iff hs (by omega) d).mp hk x)

theorem type_a_zero_size {G : Type} [Group G] [TopologicalSpace G] {m : G → Mat 0} {xs : DualPart}
    {X : Action G} (h : SpecialA m xs X) :
    xs = [] := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  cases xs with
  | nil => rfl
  | cons x xs =>
      have hx := hp x (by simp)
      rw [List.sum_cons] at hs
      omega

theorem definite_finite {cv : Bool} {z : Signs} {xs : DualPart} {X : Action (Unitary cv z)} (h :
    SpecialUnitary cv z xs X) (hz : z.1 = 0 ∨ z.2 = 0) :
    FiniteDimensional ℂ X.V := by
  let g : UnitaryFock.GroupLabel := (cv, z)
  let I := UnitaryFock.Covariant.Signature.Axis g
  letI : SecondCountableTopology (Matrix I I ℂ)ˣ :=
    BMSZ.Theory.MixedParameter.Segment.Reduction.units_count (ι := I) (R := ℂ)
  letI : SecondCountableTopology (MulOpposite ℂ) :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology ℂˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology (Unitary cv z) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  letI : CompactSpace (Unitary cv z) :=
    CompactRow.signature_group_compact (g := (cv, z)) hz
  exact type_a_compact_finite h.1 (MonoidHom.id (Unitary cv z))
    continuous_id (fun x ↦ ⟨x, rfl⟩)

theorem unitary_finite_iff {cv : Bool} {z : Signs} {xs : DualPart} {X : Action (Unitary cv z)} (h :
    SpecialUnitary cv z xs X) :
    FiniteDimensional ℂ X.V ↔ xs.length ≤ 1 := by
  refine ⟨type_a_finite_parameter h.1, ?_⟩
  intro hl
  obtain ⟨d, hd, hz⟩ := single_row_differential h.1 hl
  let g : UnitaryFock.GroupLabel := (cv, z)
  let I := UnitaryFock.Covariant.Signature.Axis g
  letI : SecondCountableTopology (Matrix I I ℂ)ˣ :=
    BMSZ.Theory.MixedParameter.Segment.Reduction.units_count (ι := I) (R := ℂ)
  letI : SecondCountableTopology ℂᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology ℂˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology ↥(compactPart g) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  letI : CompactSpace ↥(compactPart g) := compact_part_compact g
  refine type_a_compact_finite h.1 (includeCompact g) (include_continuous g) ?_
  intro x
  obtain ⟨k, hk, _⟩ := unitary_compact_representative h hd hz x
  exact ⟨k, hk⟩

end BMSZ.Theory.Paper.JAMS.Family
