import CombUnipotent.Theory.JAMSReflectedWeights

/-! # A joint highest vector and the sign of the ordered contraction -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.Highest

theorem form_restricted_scalar {f : Family} {n : ℕ} (hc : classicalSize f n) {V : Type}
    [AddCommGroup V] [Module ℂ V] (d : f.U n →ₐ[ℂ] Module.End ℂ V) (z : ℂ) (hz : ∀ v, d
    (formQuadratic hc) v = z • v) (S : Submodule ℂ V) (hs : ∀ x : f.Lie n, ∀ v ∈ S, d (ι ℂ x) v ∈
    S) (w : S) :
    (∑ i, ∑ j, (d (ι ℂ (projectedUnit hc i j))).restrict (hs (projectedUnit hc i j)) ((d (ι ℂ
      (projectedUnit hc j i))).restrict (hs (projectedUnit hc j i)) w)) = z • w := by
  exact restricted_quadratic_scalar (fun i j ↦ d (ι ℂ (projectedUnit hc i j))) z (fun v ↦ (reflected_quadratic_action hc d v).trans (hz v)) S (fun i j ↦ hs (projectedUnit hc i j)) w

theorem reflected_highest_nonnegative {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {X : Fin n → Fin n → Module.End ℂ V} [FiniteDimensional ℂ V] (hp : f = .orthogonal → n ≠ 2) (hr
    : ReflectedRelations f X) {μ : Fin n → ℂ} {v : V} (hw : TopWeight X μ v) :
    0 ≤ ((∑ i, μ i ^ 2) + ∑ i, ∑ j, if i < j then oppositeFactor f i j * (μ i - μ j) else 0).re
      := by
  have hd : ∀ i j, i < j → oppositeFactor f i j ≠ 0 → (μ i - μ j).im = 0 ∧ 0 ≤ (μ i - μ j).re := fun i j hij ha ↦ reflected_string_bound hr hw hij ha
  have hre := reflected_weight_real hp μ (reflected_weight_reverse hr hw) hd
  rw [Complex.add_re]
  exact add_nonneg (square_sum_nonneg μ hre) (reflected_pairs_nonnegative (f := f) μ hd)

theorem reflected_highest_vector {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {X :
    Fin n → Fin n → Module.End ℂ V} [FiniteDimensional ℂ V] [Nontrivial V] (hr : ReflectedRelations
    f X) :
    ∃ μ v, TopWeight X μ v := by
  let H := fun i : Fin n ↦ X i i
  let T := {a : Fin n → ℂ | ∃ w : V, w ≠ 0 ∧ ∀ i, H i w = a i • w}
  let height := fun a : Fin n → ℂ ↦ ∑ k : Fin n, -(k.val : ℝ) * (a k).re
  have ht : T.Nonempty :=
    simultaneous_weight H (reflected_commuting (X := X) (f := f) hr)
  obtain ⟨a, ⟨w, hw, he⟩, hm⟩ :=
    weight_maximum T (finite_weights H) ht height
  refine ⟨a, w, hw, he, ?_⟩
  intro i j hij
  by_contra hn
  let b := fun k : Fin n ↦ a k + projectedWeight k i j
  have hb : b ∈ T :=
    ⟨X i j w, hn, fun k ↦ reflected_raise (X := X) (f := f) hr a w he i j k⟩
  have ha : height a < height b := by
    unfold height b projectedWeight
    simp only [Complex.add_re, Complex.sub_re, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [slot_height i, slot_height j]
    exact lt_add_of_pos_right _ (reflected_slot_growth hij)
  exact ha.not_ge (hm b hb)

end BMSZ.Theory.Paper.JAMS.Family
