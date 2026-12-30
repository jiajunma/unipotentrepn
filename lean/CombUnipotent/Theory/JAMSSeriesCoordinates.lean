import CombUnipotent.Theory.JAMSSeriesBlocks
import CombUnipotent.Theory.JAMSSeriesCancellation

/-! # Skew entries and the four block sums -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology

theorem series_diagonal_slope {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (n
    : ℕ) {p r : ℕ} (E : Fin r → Fin r → Module.End ℂ V) (a : Fin p → Fin r) (h : BlockAdjoints E a
    (levelSum B n)) (T : Fin r → Fin r → ℂ) (hs : ∀ i j, conj (T (a i) (a j)) = - T (a j) (a i)) (x
    : V) :
    levelSlope B n (∑ i, ∑ j, T (a i) (a j) • E (a i) (a j)) x = 0 := by
  unfold levelSlope
  rw [level_skew_sum (B := levelSum B n) (fun i j ↦ E (a i) (a j)) h (fun i j ↦ T (a i) (a j)) hs x x, Complex.zero_re]

theorem series_four_sums {cv : Bool} {z : Signs} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q →
    Fin (z.1+z.2)} (ho : SeriesBlocks cv z a b) {M : Type} [AddCommMonoid M] (f : Fin (z.1+z.2) →
    Fin (z.1+z.2) → M) :
    ∑ i, ∑ j, f i j = (∑ i, ∑ k, f (a i) (a k)) + (∑ j, ∑ l, f (b j) (b l)) + ∑ i, ∑ j, (f (a i)
      (b j) + f (b j) (a i)) := by
  rw [ho.1 (fun i ↦ ∑ j, f i j)]
  simp_rw [show ∀ i, (∑ j, f i j) = (∑ k, f i (a k)) + ∑ l, f i (b l) from fun i ↦ ho.1 (f i)]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ f (b j) (a i))]
  ac_rfl

theorem series_index_sum (z : Signs) {M : Type} [AddCommMonoid M] (f : Fin (z.1+z.2) → M) :
    ∑ i, f i = (∑ i, f ((fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) i)) +
      ∑ j, f ((fun j : Fin z.2 ↦ finSumFinEquiv (Sum.inr j : Fin z.1 ⊕ Fin z.2)) j) := by
  have h := Equiv.sum_comp (finSumFinEquiv : Fin z.1 ⊕ Fin z.2 ≃ Fin (z.1 + z.2)) f
  rw [Fintype.sum_sum_type] at h
  exact h.symm

theorem series_reverse_blocks {cv : Bool} {z : Signs} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b :
    Fin q → Fin (z.1+z.2)} (ho : SeriesBlocks cv z a b) :
    SeriesBlocks cv z b a := by
  refine ⟨?_, ?_⟩
  · intro M inst f
    rw [ho.1 f, add_comm]
  · intro A hs
    obtain ⟨hu, hv, hc⟩ := ho.2 A hs
    refine ⟨hv, hu, fun i j ↦ ?_⟩
    rw [← hc j i, Complex.conj_conj]

theorem series_signed_entries {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (A : Signature.Sq (cv,z)) :
    signedAction X d A = ∑ i, ∑ j, unitaryColumns cv z A i j • d (generator i j) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  exact covariant_matrix_expansion (X := X) (d := d) (unitaryColumns cv z A) x

end BMSZ.Theory.Paper.JAMS
