import CombUnipotent.Analysis.ActualMarginsResidual

/-!
# The row dimensions of the induction in Construction Theorem 10.9
-/

noncomputable section
namespace BMSZ.Analysis.ActualMargins
open RootDensity

variable {s a t : Signature} {x y : ℕ} {tail : List ℕ}

/-- Two successive row deletions, with dimension shifts for the attached
signatures. The next two rows can have equal lengths. -/
structure Rows (s a t : Signature) (x y : ℕ) (tail : List ℕ) : Prop where
  src : a.kind = s.kind.dual
  next : t.kind = s.kind
  positive : 0 < y
  ordered : y ≤ x
  top : (s.dim : ℝ) = ((x :: y :: tail).sum : ℕ) + s.kind.shift
  once : (a.dim : ℝ) = ((y :: tail).sum : ℕ) + a.kind.shift
  twice : (t.dim : ℝ) = (tail.sum : ℝ) + t.kind.shift

variable (h : Rows s a t x y tail)
include h

theorem Rows.margin :
    first s a (t.dim - a.kind.nu a.dim) = (x : ℝ) - y + s.kind.delta := by
  have he := s.kind.induction_margin ((x :: y :: tail).sum : ℕ) x y
  dsimp only at he
  rw [first,h.once,h.top,h.twice,h.next,h.src]
  simp only [List.sum_cons,Nat.cast_add,add_sub_cancel_left] at he ⊢
  exact he

/-- In C* the strictness of the first pair is supplied by
quasi-distinguishedness. It is needed only for positivity of κ. -/
theorem Rows.kappa_pos (hc : s.kind = .Cstar → y < x) :
    0 < s.kind.p₀ s.dim a.dim := by
  have hx : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by have := h.positive; have := h.ordered; omega)
  have hc' (hs : s.kind = .Cstar) : 1 < (x : ℝ) := by
    have := hc hs
    have := h.positive
    exact_mod_cast (show 1 < x by omega)
  rw [h.top,h.once,h.src]
  cases e : s.kind <;> simp [Kind.p₀,Kind.dual,Kind.shift] <;> first | linarith | linarith [hc' e]

/-- All numerical hypotheses at the induction step, including the strict
second overconvergence test and the claimed exponent at equality of rows. -/
theorem Rows.theorem_10_9 :
    let μ := (t.dim : ℝ) - a.kind.nu a.dim
    s.kind.delta ≤ first s a μ ∧ loss s.kind.delta (first s a μ) = 0 ∧
    exponent s a μ = (a.dim : ℝ) - s.kind.nu s.dim ∧
    a.kind.nu a.dim + a.kind.extra ≤ s.dim ∧
    a.kind.nu a.dim + a.kind.extra - s.dim < μ ∧
    -(s.kind.p₀ s.dim a.dim) - 1 < μ ∧
    ∀ (b : Signature) (κ : ℕ), Split s a b κ →
      s.kind.nu s.dim + s.kind.extra - b.dim < exponent s a μ := by
  have hx : 0 < (x : ℝ) := by exact_mod_cast (h.positive.trans_le h.ordered)
  have hy : (y : ℝ) ≤ x := by exact_mod_cast h.ordered
  have hm := s.kind.induction_bounds (M := ((x :: y :: tail).sum : ℕ)) hx hy
  dsimp only at hm
  have hs := h.top
  have ha := h.once
  have ht := h.twice
  rw [h.src] at ha
  rw [h.next] at ht
  simp only [List.sum_cons,Nat.cast_add,add_sub_cancel_left] at hm hs ha
  rw [← hs,← ha,← ht,← h.src] at hm
  obtain ⟨hd,hl,hsize,hμ,hκ,hover⟩ := hm
  refine ⟨hd,hl,?_,hsize,hμ,hκ,fun b κ hsp ↦ ?_⟩
  · simp only [exponent,first,hl,sub_zero]
  · apply (second_margin a.dim b.dim (s.kind.nu s.dim)
      (first s a (t.dim - a.kind.nu a.dim)) s.kind.delta s.kind.extra).2.mpr
    rw [hsp.total,add_comm]
    exact hover

omit h in
/-- When the deletion leaves the empty partition there is no fictitious
second descent. In every possible kind the input rank is zero. Exponent
zero already meets the unitarity and doubling tests. -/
theorem one_row (ha : a.kind = s.kind.dual) (hx : 0 < x)
    (hs : (s.dim : ℝ) = x + s.kind.shift) (h₀ : (a.dim : ℝ) = a.kind.shift) :
    a.rank = 0 ∧ a.kind.nu a.dim + a.kind.extra ≤ s.dim ∧
    a.kind.nu a.dim + a.kind.extra - s.dim < 0 ∧
    -(s.kind.p₀ s.dim a.dim) - 1 < 0 := by
  have hi : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hu : 0 ≤ (a.dim : ℝ) := Nat.cast_nonneg _
  have hd : a.dim ≤ 1 := by
    have : (a.dim : ℝ) ≤ 1 := by
      rw [h₀]
      cases a.kind <;> norm_num [Kind.shift]
    exact_mod_cast this
  have hr := a.rank_bound
  refine ⟨by omega,?_⟩
  rw [ha] at h₀ ⊢
  cases e : s.kind <;> rw [e] at h₀ hs <;>
    simp only [Kind.nu,Kind.extra,Kind.dual,Kind.shift,Kind.p₀] at h₀ hs ⊢ <;>
    refine ⟨?_,?_,?_⟩ <;> linarith

end BMSZ.Analysis.ActualMargins
