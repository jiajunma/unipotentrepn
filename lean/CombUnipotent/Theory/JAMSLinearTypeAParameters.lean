import CombUnipotent.Theory.JAMSFiniteTypeACompact

/-! # Finite-dimensional linear actions and the quaternionic rank bound -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.UnitaryLift
open BMSZ.Theory.InducedUnitary BMSZ.Theory.Paper.JAMS.Elimination
open BMSZ.Theory.Paper.JAMS.PolarPath

theorem quaternion_finite_iff {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)} (h : SpecialA
    quaternionMatrix xs X) :
    FiniteDimensional ℂ X.V ↔ xs.length ≤ 1 := by
  exact ⟨type_a_finite_parameter h, fun hl =>
    matrix_single_row_finite (R := Quaternion ℝ) (ι := Fin n) (n := n + n) h
      SplitCenter.unitary_of_quaternion_norm hl⟩

theorem quaternion_multirow_rank {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)} (h :
    SpecialA quaternionMatrix xs X) (hl : 2 ≤ xs.length) :
    2 ≤ n := by
  by_contra hb
  have h' : n = 0 ∨ n = 1 := by omega
  rcases h' with rfl | rfl
  · have he : xs = [] := type_a_zero_size h
    simp [he] at hl
  · have he := type_a_finite_parameter h (quaternion_rank_one_finite h)
    omega

theorem quaternion_rank_one_zero {xs : DualPart} {X : Action (QuaternionGL 1)} (h : SpecialA
    quaternionMatrix xs X) {d : Family.linear.U (1 + 1) →ₐ[ℂ] Module.End ℂ X.V} (hk : Killed
    (linearValues xs) d) :
    ∀ x : Family.linear.Lie (1 + 1), d (ι ℂ x) = 0 := by
  exact type_a_finite_derivative h (quaternion_rank_one_finite h) hk

theorem real_finite_iff {n : ℕ} {xs : DualPart} {X : Action (RealGL n)} (h : SpecialA realMatrix xs
    X) :
    FiniteDimensional ℂ X.V ↔ xs.length ≤ 1 := by exact ⟨type_a_finite_parameter h, matrix_single_row_finite (R := ℝ) (ι := Fin n) h SplitCenter.unitary_of_real_norm⟩

theorem type_a_finite_all_pieces {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {xs : DualPart} {X : Action G} (h : SpecialA m xs X) (hf : FiniteDimensional ℂ X.V) {d :
    Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hk : Killed (linearValues xs) d) :
    FinitePiece d := by
  exact (type_a_single_piece_each h hk).mpr ((special_piece_iff h).mpr (type_a_finite_parameter h hf))

end BMSZ.Theory.Paper.JAMS.Family
