import CombUnipotent.Theory.JAMSCircleCoefficient
import CombUnipotent.Theory.JAMSCircleLift
import CombUnipotent.Theory.JAMSCircleLiftProofs
import CombUnipotent.Theory.JAMSCompactAction
import CombUnipotent.Analysis.QuotientDualModerate

/-! # Obtaining the same integral rotation mode on vectors and on the dual -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Analysis InducedUnitary
open scoped Real

variable {G : Type} [Group G] {T : ℝ} [Fact (0 < T)] (X : Action G)

/-- The compact group is used for integration and joint continuity. -/
theorem rotation_lift [TopologicalSpace G] (k : ℝ → G) (hc : Continuous k)
    (h0 : k 0 = 1) (ha : ∀ s t, k (s + t) = k s * k t)
    (hp : Function.Periodic k T) :
    ∃ i : Multiplicative (AddCircle T) →* G,
      Continuous (fun t : AddCircle T ↦ i (Multiplicative.ofAdd t)) ∧
      ∀ t : ℝ, i (Multiplicative.ofAdd (t : AddCircle T)) = k t := by
  let g := AddCircle.liftIco T 0 k
  obtain ⟨h, he⟩ := periodic_circle_map T k hc hp
  let i : Multiplicative (AddCircle T) →* G := {
    toFun := fun t ↦ g t.toAdd
    map_one' := by
      change g 0 = 1
      rw [← AddCircle.coe_zero, show g ((0 : ℝ) : AddCircle T) = k 0 from he 0, h0]
    map_mul' := fun s t ↦ periodic_circle_product T k ha g he s.toAdd t.toAdd }
  exact ⟨i, h, he⟩

variable [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V]

theorem rotation_joint (hc : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (i : Multiplicative (AddCircle T) →* G)
    (ho : ∀ v, Continuous fun t : AddCircle T ↦ X.act (i (.ofAdd t)) v) :
    Continuous (fun p : X.V × AddCircle T ↦ X.act (i (.ofAdd p.2)) p.1) := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.V := hc
  exact OpenCell.Compact.jointly (σ := (operators X).comp i) ho

theorem circle_mode (hn : Nontrivial X.V)
    (hc : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (i : Multiplicative (AddCircle T) →* G)
    (ho : ∀ v, Continuous fun t : AddCircle T ↦ X.act (i (.ofAdd t)) v) :
    ∃ (n : ℤ) (w : X.V) (l : X.V →L[ℂ] ℂ), l w ≠ 0 ∧
      (∀ t : AddCircle T, X.act (i (.ofAdd t)) w = AddCircle.fourier n t • w) ∧
      ∀ (t : AddCircle T) v, l (X.act (i (.ofAdd t)) v) = AddCircle.fourier n t * l v := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.V := hc
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  let σ := fun t : AddCircle T ↦ operators X (i (.ofAdd t))
  have hσ : ∀ s t v, σ (s + t) v = σ s (σ t v) := by
    intro s t v
    change operators X (i (Multiplicative.ofAdd s * Multiplicative.ofAdd t)) v = _
    rw [map_mul, map_mul]
    rfl
  obtain ⟨v, hv⟩ := exists_ne (0 : X.V)
  obtain ⟨L, hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hv
  let f : C(AddCircle T, ℂ) := ⟨fun t ↦ L (σ t v), L.continuous.comp (ho v)⟩
  have hf : f 0 ≠ 0 := by
    change L (operators X (i 1) v) ≠ 0
    rw [map_one, map_one]
    exact hL
  obtain ⟨n, h⟩ := nonzero_frequency T f hf
  have hacc := QuotientDual.accepts_compact (dk := @AddCircle.haarAddCircle T _)
    (i := id) (σ := σ) ho
  obtain ⟨w, hw⟩ := hacc (AddCircle.fourier (-n)) (AddCircle.fourier (-n)).continuous v
  have he : L w ≠ 0 := by
    rw [hw L]
    exact h
  have heig := vector_covariance σ hσ n v w hw
  obtain ⟨l, hl, hl'⟩ := dual_covariance σ L (rotation_joint X hc i ho) hσ n w he heig
  exact ⟨n, w, l, hl, heig, hl'⟩

/-- A matched vector and functional on the original Fréchet representation,
with the same sign of the frequency on both sides. -/
theorem matched_mode [TopologicalSpace G] (hn : Nontrivial X.V)
    (hc : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (ho : ∀ v, Continuous fun g ↦ X.act g v)
    (k : ℝ → G) (hk : Continuous k) (h0 : k 0 = 1)
    (ha : ∀ s t, k (s + t) = k s * k t) (hp : Function.Periodic k (2 * π)) :
    ∃ (n : ℤ) (w : X.V) (l : X.V →L[ℂ] ℂ), l w ≠ 0 ∧
      (∀ t, X.act (k t) w = Complex.exp ((t : ℂ) * ((n : ℂ) * Complex.I)) • w) ∧
      ∀ t v, l (X.act (k t) v) = Complex.exp ((t : ℂ) * ((n : ℂ) * Complex.I)) * l v := by
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  obtain ⟨i, hi, he⟩ := rotation_lift k hk h0 ha hp
  obtain ⟨n, w, l, hl, hw, hv⟩ := circle_mode X hn hc i (fun v ↦ (ho v).comp hi)
  refine ⟨n, w, l, hl, fun t ↦ ?_, fun t u ↦ ?_⟩
  · rw [← he t, hw, rotation_frequency]
  · rw [← he t, hv, rotation_frequency]

end BMSZ.Theory.Paper.JAMS.RankTwo
