import CombUnipotent.Theory.JAMSSignedBlockEntries

/-! # Compact skew identities and the two endpoints of the block gap -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator

theorem dual_extremal_sign {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace
    V] {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (hn : 3 ≤ p +
    q) (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) (ht :
    blockSum E b = -blockSum E a) (he : Relations E) (hc : ∀ i j, Continuous (E i j)) (hm : Minors
    (unshift E)) (hf : ∀ r, DualWeight (blockSum E a) r → ∃ B : Positive.Form V, (∀ x,
    Positive.Nonnegative (B x x)) ∧ (∃ x, 0 < (B x x).re) ∧ BlockAdjoints E a B ∧ BlockAdjoints E b
    B ∧ ∀ x y, B x (blockSum E a y) = (r:ℂ) * B x y) (hw : ∃ r, DualWeight (blockSum E a) r) :
    DualWeight (blockSum E a) (((max p q : ℕ) : ℝ) / 2 : ℝ) ∨ DualWeight (blockSum E a) (-(((max
      p q : ℕ) : ℝ) / 2 : ℝ)) := by
  obtain ⟨L, hL, h⟩ := extremal_block_weight hn ha hb hab ht he hc hm hf hw
  rcases h with h | h
  · exact Or.inl ⟨L, hL, h.1⟩
  · exact Or.inr ⟨L, hL, h.1⟩

theorem form_endpoint_vanishes {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin
    n} (hn : 3 ≤ p + q) (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j) (he : Relations E) (hc
    : ∀ i j, Continuous (E i j)) (hg : ∀ r, DualWeight (blockSum E a) r → ((max p q : ℕ) : ℝ) / 2 ≤
    |r|) {B : Positive.Form V} (hC : Continuous (fun z : V × V ↦ B z.1 z.2)) (hw : ∀ x y, B x
    (blockSum E a y) = ((((max p q : ℕ) : ℝ) / 2 : ℝ) : ℂ) * B x y) :
    ∀ i j x y, B x (E (a i) (b j) y) = 0 := by
  intro i j x y
  let L : V →L[ℂ] ℂ :=
    ⟨B x, hC.comp (continuous_const.prodMk continuous_id)⟩
  have h := endpoint_vanishes hn ha hab he hc hg L (by
    intro v
    exact hw x v) i j y
  exact h

theorem form_gap_of_dual_weights {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin
    n} (hn : 3 ≤ p + q) (ha : Function.Injective a) (hb : Function.Injective b) (ht : blockSum E b
    = -blockSum E a) (hm : Minors (unshift E)) (hf : ∀ r, DualWeight (blockSum E a) r → ∃ B :
    Positive.Form V, (∀ x, Positive.Nonnegative (B x x)) ∧ (∃ x, 0 < (B x x).re) ∧ BlockAdjoints E
    a B ∧ BlockAdjoints E b B ∧ ∀ x y, B x (blockSum E a y) = (r:ℂ) * B x y) :
    ∀ r, DualWeight (blockSum E a) r → ((max p q : ℕ) : ℝ) / 2 ≤ |r| := by
  intro r hr
  obtain ⟨B, hp, hx, hA, hB, hw⟩ := hf r hr
  exact block_weight_gap hn ha hb ht hm B hp hx hA hB hw

theorem form_negative_to_opposite {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n →
    Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (ht : blockSum E b = -blockSum
    E a) {B : Positive.Form V} (hw : ∀ x y, B x (blockSum E a y) = ((-(((max p q : ℕ) : ℝ) / 2 : ℝ)
    : ℝ) : ℂ) * B x y) :
    ∀ x y, B x (blockSum E b y) = ((((max q p : ℕ) : ℝ) / 2 : ℝ) : ℂ) * B x y := by
  intro x y
  rw [ht, LinearMap.neg_apply, map_neg, hw, Complex.ofReal_neg, neg_mul, neg_neg, max_comm q p]

theorem signed_average_mode {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hj : Continuous (fun p : X.V ×
    ↥(compactPart (cv,z)) ↦ X.act (includeCompact (cv,z) p.2) p.1)) (ht : (∀ (k : compactPart
    (cv,z)) x, X.act (includeCompact (cv,z) k) (firstTrace X d x) = firstTrace X d (X.act
    (includeCompact (cv,z) k) x))) (r : ℝ) (hr : DualWeight (firstTrace X d) r) :
    ∃ B : Positive.Form X.V, Continuous (fun p : X.V × X.V ↦ B p.1 p.2) ∧ (∀ x,
      Positive.Nonnegative (B x x)) ∧ (∃ x, 0 < (B x x).re) ∧ (∀ k x y, B (X.act (includeCompact
      (cv,z) k) x) (X.act (includeCompact (cv,z) k) y) = B x y) ∧ ∀ x y, B x (firstTrace X d y)
      = (r:ℂ) * B x y := by
  letI : CompactSpace ↥(compactPart (cv, z)) := compact_part_compact (cv, z)
  obtain ⟨L, hL, hw⟩ := hr
  exact compact_weight_form X (includeCompact (cv, z)) hj (firstTrace X d) ht (r : ℂ) L hL hw

theorem signed_imaginary_entry_skew {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) {B
    : Positive.Form X.V} (hC : Continuous (fun u : X.V × X.V ↦ B u.1 u.2)) (hp : ∀ x,
    Positive.Nonnegative (B x x)) (hi : ∀ k x y, B (X.act (includeCompact (cv,z) k) x) (X.act
    (includeCompact (cv,z) k) y) = B x y) (i j : Signature.Axis (cv,z)) (hij : Covariant.sign i =
    Covariant.sign j) (x y : X.V) :
    B ((Complex.I • (d (generator (finSumFinEquiv i) (finSumFinEquiv j)) + d (generator
      (finSumFinEquiv j) (finSumFinEquiv i)))) x) y + B x ((Complex.I • (d (generator
      (finSumFinEquiv i) (finSumFinEquiv j)) + d (generator (finSumFinEquiv j) (finSumFinEquiv
      i)))) y) = 0 := by
  have ht := signed_compact_skew (z := z) hd hC hp hi _ (root_imaginary_skew i j)
    (signed_imaginary_entry_matrix (cv := cv) i j hij) x y
  rw [map_smul, map_add, signed_entry, signed_entry] at ht
  exact ht

theorem signed_opposite_trace {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hn : 3 ≤ z.1+z.2) (hk : Family.Killed
    (linearValues [z.1+z.2-1,1]) d) :
    blockSum (fun i j ↦ d (generator i j)) (fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i : Fin
      z.1 ⊕ Fin z.2)) = -firstTrace X d := by
  have hh := signed_diagonal_sum (z := z) (fun i j ↦ d (generator i j))
  rw [signed_diagonal_zero hn hk, signed_trace_value (X := X) (d := d)] at hh
  apply add_left_cancel (a := firstTrace X d)
  rw [hh]
  simp

theorem signed_real_entry_skew {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) {B
    : Positive.Form X.V} (hC : Continuous (fun u : X.V × X.V ↦ B u.1 u.2)) (hp : ∀ x,
    Positive.Nonnegative (B x x)) (hi : ∀ k x y, B (X.act (includeCompact (cv,z) k) x) (X.act
    (includeCompact (cv,z) k) y) = B x y) (i j : Signature.Axis (cv,z)) (hij : Covariant.sign i =
    Covariant.sign j) (x y : X.V) :
    B ((d (generator (finSumFinEquiv i) (finSumFinEquiv j)) - d (generator (finSumFinEquiv j)
      (finSumFinEquiv i))) x) y + B x ((d (generator (finSumFinEquiv i) (finSumFinEquiv j)) - d
      (generator (finSumFinEquiv j) (finSumFinEquiv i))) y) = 0 := by
  have ht := signed_compact_skew (z := z) hd hC hp hi _ (root_difference_skew i j)
    (signed_real_entry_matrix (cv := cv) (z := z) i j hij) x y
  simpa only [map_sub, signed_entry] using ht

end BMSZ.Theory.Paper.JAMS
