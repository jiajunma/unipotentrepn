import CombUnipotent.Theory.JAMSLinearTypeAParameters

/-! # Finite dimension and the Lie witnesses of the four type A rows -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.UnitaryLift
open BMSZ.Theory.InducedUnitary BMSZ.Theory.Paper.JAMS.Elimination
open BMSZ.Theory.Paper.JAMS.PolarPath

theorem definite_parameter {cv : Bool} {z : Signs} {xs : DualPart} {X : Action (Unitary cv z)} (h :
    SpecialUnitary cv z xs X) (hz : z.1 = 0 ∨ z.2 = 0) :
    xs.length ≤ 1 := by exact type_a_finite_parameter h.1 (definite_finite h hz)

theorem definite_zero_differential {cv : Bool} {z : Signs} {xs : DualPart} {X : Action (Unitary cv
    z)} (h : SpecialUnitary cv z xs X) (hz : z.1 = 0 ∨ z.2 = 0) {d : Family.linear.U (z.1 + z.2)
    →ₐ[ℂ] Module.End ℂ X.V} (hk : Killed (linearValues xs) d) :
    ∀ x : Family.linear.Lie (z.1 + z.2), d (ι ℂ x) = 0 := by exact type_a_finite_derivative h.1 (definite_finite h hz) hk

theorem quaternion_finite_all_iff {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)} (h :
    SpecialA quaternionMatrix xs X) {d : Family.linear.U (n + n) →ₐ[ℂ] Module.End ℂ X.V} (hk :
    Killed (linearValues xs) d) :
    FiniteDimensional ℂ X.V ↔ FinitePiece d := by
  exact (quaternion_finite_iff h).trans ((type_a_single_piece_each h hk).trans (special_piece_iff h)).symm

theorem quaternion_finite_zero_iff {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)} (h :
    SpecialA quaternionMatrix xs X) {d : Family.linear.U (n + n) →ₐ[ℂ] Module.End ℂ X.V} (hk :
    Killed (linearValues xs) d) :
    FiniteDimensional ℂ X.V ↔ ∀ x : Family.linear.Lie (n + n), d (ι ℂ x) = 0 := by exact (quaternion_finite_iff h).trans (type_a_zero_iff_single h hk).symm

theorem quaternion_piece_finite_iff {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)} (h :
    SpecialA quaternionMatrix xs X) :
    FiniteDimensional ℂ X.V ↔ SpecialPiece (quaternionMatrix) xs X := by
  exact (quaternion_finite_iff h).trans (special_piece_iff h).symm

theorem quaternion_small_finite {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)} (h : SpecialA
    quaternionMatrix xs X) (hn : n ≤ 1) :
    FiniteDimensional ℂ X.V := by
  apply (quaternion_finite_iff h).mpr
  by_contra! hl
  have hh := quaternion_multirow_rank h (by omega)
  omega

theorem real_finite_all_iff {n : ℕ} {xs : DualPart} {X : Action (RealGL n)} (h : SpecialA
    realMatrix xs X) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hk : Killed (linearValues xs)
    d) :
    FiniteDimensional ℂ X.V ↔ FinitePiece d := by
  exact (real_finite_iff h).trans ((type_a_single_piece_each h hk).trans (special_piece_iff h)).symm

theorem real_finite_zero_iff {n : ℕ} {xs : DualPart} {X : Action (RealGL n)} (h : SpecialA
    realMatrix xs X) {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hk : Killed (linearValues xs)
    d) :
    FiniteDimensional ℂ X.V ↔ ∀ x : Family.linear.Lie n, d (ι ℂ x) = 0 := by exact (real_finite_iff h).trans (type_a_zero_iff_single h hk).symm

theorem real_piece_finite_iff {n : ℕ} {xs : DualPart} {X : Action (RealGL n)} (h : SpecialA
    realMatrix xs X) :
    FiniteDimensional ℂ X.V ↔ SpecialPiece (realMatrix) xs X := by
  exact (real_finite_iff h).trans (special_piece_iff h).symm

theorem real_small_finite {n : ℕ} {xs : DualPart} {X : Action (RealGL n)} (h : SpecialA realMatrix
    xs X) (hn : n ≤ 1) :
    FiniteDimensional ℂ X.V := by
  apply (real_finite_iff h).mpr
  by_contra! hl
  have hh := real_multirow_rank h (by omega)
  omega

theorem unitary_finite_all_iff {cv : Bool} {z : Signs} {xs : DualPart} {X : Action (Unitary cv z)}
    (h : SpecialUnitary cv z xs X) {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hk :
    Killed (linearValues xs) d) :
    FiniteDimensional ℂ X.V ↔ FinitePiece d := by exact (unitary_finite_iff h).trans (((type_a_single_piece_each h.1 hk).trans (special_piece_iff h.1)).symm)

theorem unitary_finite_zero_iff {cv : Bool} {z : Signs} {xs : DualPart} {X : Action (Unitary cv z)}
    (h : SpecialUnitary cv z xs X) {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hk :
    Killed (linearValues xs) d) :
    FiniteDimensional ℂ X.V ↔ ∀ x : Family.linear.Lie (z.1 + z.2), d (ι ℂ x) = 0 := by exact (unitary_finite_iff h).trans (type_a_zero_iff_single h.1 hk).symm

theorem unitary_piece_finite_iff {cv : Bool} {z : Signs} {xs : DualPart} {X : Action (Unitary cv
    z)} (h : SpecialUnitary cv z xs X) :
    FiniteDimensional ℂ X.V ↔ SpecialPiece (unitaryMatrix (cv := cv) (z := z)) xs X := by
  exact (unitary_finite_iff h).trans ((special_piece_iff h.1).symm)

end BMSZ.Theory.Paper.JAMS.Family
