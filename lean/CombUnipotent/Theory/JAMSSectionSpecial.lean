import CombUnipotent.Theory.JAMSSectionParameter

/-! # The finite subquotient test on the original special actions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Theory.UnitaryLift BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS.TrivialWeight

theorem linear_section_iff_piece {n : ℕ} {xs : DualPart} (hs : xs.sum = n) (hp : ∀ i ∈ xs, 0 < i)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d : Family.linear.U n →ₐ[ℂ] Module.End
    ℂ V} (hk : Killed (linearValues xs) d) :
    FiniteLieSubquotient d ↔ FinitePiece d := by
  exact (linear_subquotient_iff hs hp hk).trans (finite_piece_iff hs hp hk).symm

theorem linear_section_no_quotient {n : ℕ} {xs : DualPart} (hs : xs.sum = n) (hp : ∀ i ∈ xs, 0 < i)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d : Family.linear.U n →ₐ[ℂ] Module.End
    ℂ V} (hk : Killed (linearValues xs) d) {W : Type} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    [FiniteDimensional ℂ W] {e : Family.linear.U n →ₐ[ℂ] Module.End ℂ W} (hl : 2 ≤ xs.length) (q :
    V →ₗ[ℂ] W) (hi : ∀ x : Family.linear.Lie n, ∀ v, q (d (ι ℂ x) v) = e (ι ℂ x) (q v)) :
    ¬ Function.Surjective q := by
  intro hq
  exact (linear_nonzero_section_infinite hs hp hk (section_of_surjective q hq hi) hl) inferInstance

theorem quaternion_no_finite_subquotient {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)} (h :
    SpecialA quaternionMatrix xs X) (hl : 2 ≤ xs.length) {d : Family.linear.U (n + n) →ₐ[ℂ]
    Module.End ℂ X.V} (hk : Killed (linearValues xs) d) :
    ¬ FiniteLieSubquotient d := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  letI : Nontrivial X.V := h.2.1.1
  intro hf
  have he := (linear_subquotient_iff hs hp hk).mp hf
  omega

theorem real_no_finite_subquotient {n : ℕ} {xs : DualPart} {X : Action (RealGL n)} (h : SpecialA
    realMatrix xs X) (hl : 2 ≤ xs.length) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hk :
    Killed (linearValues xs) d) :
    ¬ FiniteLieSubquotient d := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  letI : Nontrivial X.V := h.2.1.1
  intro hf
  have he := (linear_subquotient_iff hs hp hk).mp hf
  omega

theorem special_section_iff_piece {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {xs : DualPart} {X : Action G} (h : SpecialA m xs X) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ
    X.V} (hk : Killed (linearValues xs) d) :
    FiniteLieSubquotient d ↔ SpecialPiece m xs X := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  letI : Nontrivial X.V := h.2.1.1
  exact (linear_subquotient_iff hs hp hk).trans (special_piece_iff h).symm

theorem special_some_subquotient_iff {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat
    n} {xs : DualPart} {X : Action G} (h : SpecialA m xs X) :
    (∃ d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V, TypeACW m X d ∧ Differentiates m X d ∧
      Killed (linearValues xs) d ∧ FiniteLieSubquotient d) ↔ xs.length ≤ 1 := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  letI : Nontrivial X.V := h.2.1.1
  constructor
  · rintro ⟨d, _, _, hk, hf⟩
    exact (linear_subquotient_iff hs hp hk).mp hf
  · intro hl
    obtain ⟨d, hcw, hd, hk⟩ := h.2.2
    exact ⟨d, hcw, hd, hk, (linear_subquotient_iff hs hp hk).mpr hl⟩

theorem special_subquotient_iff {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {xs : DualPart} {X : Action G} (h : SpecialA m xs X) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ
    X.V} (hk : Killed (linearValues xs) d) :
    FiniteLieSubquotient d ↔ xs.length ≤ 1 := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
  letI : Nontrivial X.V := h.2.1.1
  exact linear_subquotient_iff hs hp hk

theorem unitary_no_finite_subquotient {cv : Bool} {z : Signs} {xs : DualPart} {X : Action (Unitary
    cv z)} (h : SpecialUnitary cv z xs X) (hl : 2 ≤ xs.length) {d : Family.linear.U (z.1 + z.2)
    →ₐ[ℂ] Module.End ℂ X.V} (hk : Killed (linearValues xs) d) :
    ¬ FiniteLieSubquotient d := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1.1
  letI : Nontrivial X.V := h.1.2.1.1
  intro hf
  have he := (linear_subquotient_iff hs hp hk).mp hf
  omega

end BMSZ.Theory.Paper.JAMS.Family
