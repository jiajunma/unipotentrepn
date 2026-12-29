import CombUnipotent.Theory.JAMSBlockGap
import CombUnipotent.Theory.JAMSQuadraticAction

/-! # Descent by precomposition with a matrix entry -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Analysis Highest

variable {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n}

/-- A weight in the continuous dual, with the precomposition convention. -/
def DualWeight (D : Module.End ℂ V) (r : ℝ) : Prop :=
  ∃ L : V →L[ℂ] ℂ, (∃ x, L x ≠ 0) ∧ ∀ x, L (D x) = (r : ℂ) * L x

theorem dual_weight_neg {D : Module.End ℂ V} {r : ℝ} (h : DualWeight D r) :
    DualWeight (-D) (-r) := by
  obtain ⟨L, hL, hw⟩ := h
  exact ⟨L, hL, opposite_dual_weight L D r hw⟩

theorem entry_lowers (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j)
    (he : Relations E) (hc : ∀ i j, Continuous (E i j))
    {r : ℝ} (L : V →L[ℂ] ℂ) (hr : ∀ x, L (blockSum E a x) = (r : ℂ) * L x)
    (i : Fin p) (j : Fin q) (v : V) (hv : L (E (a i) (b j) v) ≠ 0) :
    DualWeight (blockSum E a) (r - 1) := by
  let R : V →L[ℂ] V := ⟨E (a i) (b j), hc _ _⟩
  exact ⟨L.comp R, ⟨v, hv⟩,
    dual_shift_down (blockSum E a) r L hr (E (a i) (b j)) (block_raises E he a b ha hab i j)⟩

theorem dual_weight_step (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j)
    (ht : blockSum E b = -blockSum E a) (he : Relations E)
    (hc : ∀ i j, Continuous (E i j)) (hm : Minors (unshift E))
    {r : ℝ} (hr : ((max p q : ℕ) : ℝ) / 2 < r) (hw : DualWeight (blockSum E a) r) :
    DualWeight (blockSum E a) (r - 1) := by
  obtain ⟨L, ⟨v, hv⟩, hL⟩ := hw
  have h := opposite_product hm a b hab ht
  simp only [Fintype.card_fin] at h
  have hn : L ((∑ i, ∑ j, E (a i) (b j) * E (b j) (a i)) v) ≠ 0 := by
    rw [h, dual_product _ r L hL]
    exact dual_product_nonzero hr hv
  obtain ⟨i, j, x, hx⟩ := nonzero_first_factor L (fun i j ↦ E (a i) (b j))
    (fun i j ↦ E (b j) (a i)) v hn
  exact entry_lowers ha hab he hc L hL i j x hx

/-- At the endpoint the gap excludes the next precomposition.
This applies to every functional at that weight, including its compact translates. -/
theorem endpoint_vanishes (hn : 3 ≤ p + q) (ha : Function.Injective a)
    (hab : ∀ i j, a i ≠ b j) (he : Relations E) (hc : ∀ i j, Continuous (E i j))
    (hg : ∀ r, DualWeight (blockSum E a) r → ((max p q : ℕ) : ℝ) / 2 ≤ |r|)
    (L : V →L[ℂ] ℂ) (hr : ∀ x, L (blockSum E a x) =
      ((((max p q : ℕ) : ℝ) / 2 : ℝ) : ℂ) * L x)
    (i : Fin p) (j : Fin q) (v : V) : L (E (a i) (b j) v) = 0 := by
  by_contra h
  have h' := hg _ (entry_lowers ha hab he hc L hr i j v h)
  exact (endpoint_gap (half_larger_one (larger_block_ne hn))).not_ge h'

theorem reach_endpoint (hn : 3 ≤ p + q) (ha : Function.Injective a)
    (hab : ∀ i j, a i ≠ b j) (ht : blockSum E b = -blockSum E a)
    (he : Relations E) (hc : ∀ i j, Continuous (E i j)) (hm : Minors (unshift E))
    (hg : ∀ r, DualWeight (blockSum E a) r → ((max p q : ℕ) : ℝ) / 2 ≤ |r|)
    {r : ℝ} (hr : ((max p q : ℕ) : ℝ) / 2 ≤ r) (hw : DualWeight (blockSum E a) r) :
    ∃ L : V →L[ℂ] ℂ, (∃ x, L x ≠ 0) ∧
      (∀ x, L (blockSum E a x) = ((((max p q : ℕ) : ℝ) / 2 : ℝ) : ℂ) * L x) ∧
      ∀ i j x, L (E (a i) (b j) x) = 0 := by
  have hstep : ∀ t : ℝ, ((max p q : ℕ) : ℝ) / 2 < t → DualWeight (blockSum E a) t →
      ((max p q : ℕ) : ℝ) / 2 ≤ t - 1 ∧ DualWeight (blockSum E a) (t - 1) := by
    intro t h ht'
    have hs := dual_weight_step ha hab ht he hc hm h ht'
    exact ⟨same_outer_interval (half_larger_one (larger_block_ne hn)) h (hg _ hs), hs⟩
  obtain ⟨L, hL, hl⟩ := descend_interval (DualWeight (blockSum E a)) hstep hr hw
  exact ⟨L, hL, hl, endpoint_vanishes hn ha hab he hc hg L hl⟩

end BMSZ.Theory.Paper.JAMS.Minimal
