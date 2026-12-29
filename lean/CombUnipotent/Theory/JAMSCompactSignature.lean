import CombUnipotent.Fock.CovariantSignature
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix

/-! # The Gram and phase equations for a definite signature -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.CompactRow
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature Matrix
open scoped ComplexConjugate

theorem definite_sign {g : GroupLabel} (h : g.2.1 = 0 ∨ g.2.2 = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i : Axis g, sign i = c := by
  rcases h with hpos | hneg
  · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
    intro i
    rcases i with i | i
    · have hi := i.isLt
      exfalso
      omega
    · rfl
  · refine ⟨1, one_ne_zero, ?_⟩
    intro i
    rcases i with i | i
    · rfl
    · have hi := i.isLt
      exfalso
      omega

theorem definite_gram {g : GroupLabel} {c : ℂ} (hs : ∀ i : Axis g, sign i = c) (v w : V g) :
    Q g v w = c * ∑ k, conj (w k) * v k := by
  unfold Q
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hs k]
  ring

theorem phase_unitary {g : GroupLabel} {A : Sq g} {z : ℂ}
    (ha : A ∈ Matrix.unitaryGroup (Axis g) ℂ) (hz : Phase g A z) :
    z ∈ _root_.unitary ℂ := by
  unfold Phase at hz
  split_ifs at hz
  · have hnormdet : ‖A.det‖ = 1 :=
      CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary ha)
    have hnorm : ‖z‖ ^ 2 = 1 := by
      have h := congrArg (fun w : ℂ => ‖w‖) hz
      rw [norm_pow, hnormdet] at h
      exact h
    have hmul : z * conj z = 1 := by
      simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    change star z * z = 1 ∧ z * star z = 1
    have hstar : star z = conj z := rfl
    rw [hstar]
    constructor
    · rw [mul_comm]
      exact hmul
    · exact hmul
  · rw [hz]
    exact (_root_.unitary ℂ).one_mem

theorem form_continuous {g : GroupLabel} (v w : V g) :
    Continuous (fun A : Sq g ↦ Q g (A *ᵥ v) (A *ᵥ w)) := by
  unfold Q Matrix.mulVec dotProduct
  fun_prop

theorem isometry_closed {g : GroupLabel}
    (hc : ∀ v w : V g, Continuous (fun A : Sq g ↦ Q g (A *ᵥ v) (A *ᵥ w))) :
    IsClosed {A : Sq g | Signature.Unitary g A} := by
  simp only [Signature.Unitary, Set.ofPred_forall]
  apply isClosed_iInter
  intro v
  apply isClosed_iInter
  intro w
  exact isClosed_eq (hc v w) continuous_const

theorem phase_closed (g : GroupLabel) :
    IsClosed {p : (Sq g)ˣ × ℂˣ | Phase g p.1.val p.2.val} := by
  have hA : Continuous (fun p : (Sq g)ˣ × ℂˣ ↦ p.1.val) :=
    Units.continuous_val.comp continuous_fst
  have hz : Continuous (fun p : (Sq g)ˣ × ℂˣ ↦ p.2.val) :=
    Units.continuous_val.comp continuous_snd
  cases hg : g.1 with
  | false =>
      simpa [Phase, hg] using
        (isClosed_eq hz
          (continuous_const : Continuous (fun _ : (Sq g)ˣ × ℂˣ ↦ (1 : ℂ))))
  | true =>
      simpa [Phase, hg] using
        (isClosed_eq (hz.pow 2) hA.matrix_det)

theorem ambient_compact {R : Type} [Monoid R] [StarMul R] [TopologicalSpace R]
    [ContinuousStar R] [CompactSpace (_root_.unitary R)] :
    IsCompact (Set.range (_root_.Unitary.toUnits : _root_.unitary R → Rˣ)) := by
  exact isCompact_range (Units.continuous_iff.mpr ⟨continuous_subtypeVal, continuous_subtypeVal.star⟩)

theorem in_unitary_range {R : Type} [Monoid R] [StarMul R] (x : Rˣ)
    (hx : x.val ∈ _root_.unitary R) :
    x ∈ Set.range (_root_.Unitary.toUnits : _root_.unitary R → Rˣ) := by exact ⟨⟨x.val, hx⟩, Units.ext rfl⟩

end BMSZ.Theory.Paper.JAMS.CompactRow
