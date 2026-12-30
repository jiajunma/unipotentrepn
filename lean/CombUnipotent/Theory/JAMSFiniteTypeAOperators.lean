import CombUnipotent.Theory.JAMSCompactDimension
import CombUnipotent.Theory.JAMSFiniteCriterion

/-! # Compact representatives of the type A operators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.UnitaryLift
open BMSZ.Theory.InducedUnitary BMSZ.Theory.Paper.JAMS.Elimination
open BMSZ.Theory.Paper.JAMS.PolarPath

theorem rank_one_phase_image {R : Type} [NormedDivisionRing R] [NormedAlgebra ℝ R] [StarRing R] {n
    : ℕ} {m : GL (Fin 1) R → Mat n} {xs : DualPart} {X : Action (GL (Fin 1) R)} (h : SpecialA m xs
    X) (hn : ∀ a : R, ‖a‖ = 1 → a ∈ _root_.unitary R) (hc : ∀ (r : ℝ), 0 < r → ∀ g : GL (Fin 1) R,
    g.val = Matrix.scalar (Fin 1) (algebraMap ℝ R r) → X.act g = 1) (g : GL (Fin 1) R) :
    ∃ u : _root_.unitary R, X.act g = X.act (SplitCenter.phase R u) := by
  obtain ⟨r, u, hr, hg⟩ := SplitCenter.polar hn g
  have hscalar : (g * (SplitCenter.phase R u)⁻¹).val =
      Matrix.scalar (Fin 1) (algebraMap ℝ R r) := by
    rw [Units.val_mul, hg, mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
  refine ⟨u, ?_⟩
  calc
    X.act g = X.act ((g * (SplitCenter.phase R u)⁻¹) * SplitCenter.phase R u) := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = X.act (SplitCenter.phase R u) := by
      rw [map_mul, hc r hr _ hscalar, one_mul]

theorem real_multirow_rank {n : ℕ} {xs : DualPart} {X : Action (RealGL n)} (h : SpecialA realMatrix
    xs X) (hl : 2 ≤ xs.length) :
    2 ≤ n := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  have aux : ∀ ys : List ℕ, (∀ x ∈ ys, 0 < x) → ys.length ≤ ys.sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons x ys ih =>
      intro ht
      have hx := ht x (by simp)
      have hy := ih (fun y hmem ↦ ht y (List.mem_cons_of_mem _ hmem))
      rw [List.length_cons, List.sum_cons]
      omega
  rw [← hs]
  exact hl.trans (aux xs hp)

theorem single_row_direction {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n} {xs
    : DualPart} {X : Action G} (h : SpecialA m xs X) (hl : xs.length ≤ 1) (c : ℝ → G) (hc :
    OpenCell.Compact.Direction c) (t : ℝ) :
    X.act (c t) = 1 := by
  obtain ⟨_, hd, hz⟩ := single_row_differential h hl
  exact specialA_zero_on_direction h hd hz c hc t

theorem type_a_compact_finite {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] {G : Type} [Group G] [TopologicalSpace
    G] {n : ℕ} {m : G → Mat n} {xs : DualPart} {X : Action G} (h : SpecialA m xs X) (i : K →* G)
    (hi : Continuous i) (hall : ∀ g, ∃ k, X.act g = X.act (i k)) :
    FiniteDimensional ℂ X.V := by
  obtain ⟨_, hs, _, ⟨hp, hf, hc, ho, _⟩, _⟩ := h
  letI : PolynormableSpace ℂ X.V := hp
  letI : FirstCountableTopology X.V := hf
  exact finite_of_compact_operators X i hs hc (fun v ↦ (ho v).comp hi) hall

theorem type_a_finite_orbit_iff {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {xs : DualPart} {X : Action G} (h : SpecialA m xs X) :
    FiniteDimensional ℂ X.V ↔ ∃ S : Submodule ℂ X.V, S ≠ ⊥ ∧ FiniteDimensional ℂ S ∧ ∀ g v, v ∈
      S → X.act g v ∈ S := by
  constructor
  · intro hf
    letI : Nontrivial X.V := h.2.1.1
    letI : FiniteDimensional ℂ X.V := hf
    exact ⟨⊤, top_ne_bot, inferInstance, fun _ _ _ ↦ by simp⟩
  · rintro ⟨S, hn, hf, hi⟩
    exact finite_of_simple_piece X h.2.1 S (Submodule.nontrivial_iff_ne_bot.mpr hn) hf hi

theorem type_a_finite_parameter {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {xs : DualPart} {X : Action G} (h : SpecialA m xs X) (hd : FiniteDimensional ℂ X.V) :
    xs.length ≤ 1 := by
  letI : FiniteDimensional ℂ X.V := hd
  exact special_piece_length (piece_of_finite h)

theorem type_a_multirow_generator {n : ℕ} {xs : DualPart} (hs : xs.sum = n) (hp : ∀ i ∈ xs, 0 < i)
    (hl : 2 ≤ xs.length) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d :
    Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hd : Killed (linearValues xs) d) :
    ∃ x : Family.linear.Lie n, d (ι ℂ x) ≠ 0 := by
  by_contra he
  push_neg at he
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hpiece : FinitePiece d :=
    Highest.stable_line (fun x : Family.linear.Lie n ↦ d (ι ℂ x)) he v hv
  have hb := (finite_piece_iff hs hp hd).mp hpiece
  omega

theorem unitary_compact_representative {cv : Bool} {z : Signs} {xs : DualPart} {X : Action (Unitary
    cv z)} (h : SpecialUnitary cv z xs X) {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates unitaryMatrix X d) (hz : ∀ x : Family.linear.Lie (z.1 + z.2), d (ι ℂ x) =
    0) (x : Unitary cv z) :
    ∃ k : compactPart (cv, z), X.act x = X.act (includeCompact (cv, z) k) ∧
      UnitaryFock.Covariant.Signature.scalar (cv, z) (includeCompact (cv, z) k) =
      UnitaryFock.Covariant.Signature.scalar (cv, z) x := by
  let g : UnitaryFock.GroupLabel := (cv, z)
  obtain ⟨c, k, hc, he, hs⟩ := compact_representative (UnitaryFock.Opposition.metric g) (Family.signature_metric_square g) (fun _ ↦ ⟨Family.metric_of_unitary, Family.unitary_of_metric⟩) x
  refine ⟨k, ?_, hs⟩
  rw [← he, map_mul, specialA_zero_on_direction h.1 hd hz c hc, mul_one]

theorem zero_differential_phase {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type}
    [NormedDivisionRing R] [NormedAlgebra ℝ R] [StarRing R] {n : ℕ} {m : GL ι R → Mat n} {xs :
    DualPart} {X : Action (GL ι R)} (h : SpecialA m xs X) (hn : ∀ a : R, ‖a‖ = 1 → a ∈
    _root_.unitary R) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates m X d)
    (hz : ∀ x : Family.linear.Lie n, d (UniversalEnvelopingAlgebra.ι ℂ x) = 0) (hφ : ∀ (i : ι) (v :
    ι → R) (hv : v i = 0), X.act (shear i v hv) = 1) (g : GL ι R) :
    ∃ v : ι → _root_.unitary R, X.act g = X.act (diagonalPhase R v) := by
  obtain ⟨u, hu⟩ := diagonal_image X.act hφ g
  obtain ⟨r, v, hv⟩ := diagonal_normalization hn u
  refine ⟨v, ?_⟩
  rw [hu, hv, map_mul, specialA_zero_on_direction h hd hz _ (diagonal_direction R r), one_mul]

theorem zero_differential_shear {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type}
    [NormedDivisionRing R] [NormedAlgebra ℝ R] [StarRing R] {n : ℕ} {m : GL ι R → Mat n} {xs :
    DualPart} {X : Action (GL ι R)} (h : SpecialA m xs X) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ
    X.V} (hd : Differentiates m X d) (hz : ∀ x : Family.linear.Lie n, d
    (UniversalEnvelopingAlgebra.ι ℂ x) = 0) (i : ι) (v : ι → R) (hv : v i = 0) :
    X.act (shear i v hv) = 1 := by
  have hsq := shear_square i v hv
  have ht := specialA_zero_on_direction h hd hz _ (shear_direction _ hsq) 1
  rw [shear_time_one] at ht
  exact ht

end BMSZ.Theory.Paper.JAMS.Family
