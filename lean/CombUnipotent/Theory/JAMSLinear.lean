import CombUnipotent.Theory.JAMSScalarAction
import CombUnipotent.Theory.JAMSPolar
import CombUnipotent.Theory.JAMSClassicalCompact

/-! # The linear rows in small ranks and the remaining statement of Theorem 2.1 -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Orbit SplitCenter UnitaryLift

theorem real_scalar {n : ℕ} {xs : DualPart} {X : Action (RealGL n)}
    (h : SpecialA realMatrix xs X) (r : ℝ) (hr : 0 < r) (g : RealGL n)
    (hg : g.val = Matrix.scalar (Fin n) r) : X.act g = 1 := by
  have he : g = dilation ℝ n (Real.log r) := by
    apply Units.ext
    rw [hg, dilation_val, Real.exp_log hr] <;> rfl
  rw [he]
  exact scalar_action h _ (dilation_direction ℝ n) real_dilation_entry _

theorem quaternion_scalar {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)}
    (h : SpecialA quaternionMatrix xs X) (r : ℝ) (hr : 0 < r) (g : QuaternionGL n)
    (hg : g.val = Matrix.scalar (Fin n) (algebraMap ℝ (Quaternion ℝ) r)) : X.act g = 1 := by
  have he : g = dilation (Quaternion ℝ) n (Real.log r) := by
    apply Units.ext
    rw [hg, dilation_val, Real.exp_log hr]
  rw [he]
  exact scalar_action h _ (dilation_direction (Quaternion ℝ) n) quaternion_dilation_entry _

theorem real_small {n : ℕ} (hn : n ≤ 1) (xs : DualPart) (X : Action (RealGL n))
    (h : SpecialA realMatrix xs X) : Unitarizable X := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact rank_zero h
  · exact rank_one h unitary_of_real_norm (real_scalar h)

theorem quaternion_small {n : ℕ} (hn : n ≤ 1) (xs : DualPart) (X : Action (QuaternionGL n))
    (h : SpecialA quaternionMatrix xs X) : Unitarizable X := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact rank_zero h
  · exact rank_one h unitary_of_quaternion_norm (quaternion_scalar h)

/-- Ranks are taken over the indicated division ring. In the second
conjunct the partition has size twice the quaternionic rank. -/
def HigherLinearStatement : Prop :=
  (∀ (n : ℕ), 2 ≤ n → ∀ (xs : DualPart) (X : Action (RealGL n)),
    SpecialA realMatrix xs X → Unitarizable X) ∧
  (∀ (n : ℕ), 2 ≤ n → ∀ (xs : DualPart) (X : Action (QuaternionGL n)),
    SpecialA quaternionMatrix xs X → Unitarizable X)

theorem linear_iff_higher : LinearStatement ↔ HigherLinearStatement := by
  refine ⟨fun h ↦ ⟨fun n _ ↦ h.1 n, fun n _ ↦ h.2 n⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · intro n xs X hx
    rcases le_or_gt 2 n with hn | hn
    · exact h.1 n hn xs X hx
    · exact real_small (by omega) xs X hx
  · intro n xs X hx
    rcases le_or_gt 2 n with hn | hn
    · exact h.2 n hn xs X hx
    · exact quaternion_small (by omega) xs X hx

theorem reduced : Theorem21 ↔
    HigherLinearStatement ∧ IndefiniteUnitaryStatement ∧ PositiveRankClassicalStatement := by
  rw [compact_reduction, linear_iff_higher]

end BMSZ.Theory.Paper.JAMS
