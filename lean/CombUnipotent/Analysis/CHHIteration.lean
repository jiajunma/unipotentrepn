import CombUnipotent.Analysis.CHHTotal
import CombUnipotent.Analysis.CHHSeparate
import CombUnipotent.Analysis.CHHSupport
import CombUnipotent.Analysis.CHHContract

/-! # Propagation and energy of iterated compact tests -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology
open scoped InnerProductSpace Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {f : Fin r → G → ℂ}
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {F : Fin r → Fin r → G → ℂ} (L : DualTest D r)

def iterate (L : DualTest D r) (e : ℝ) (hF : GoodMatrix F) :
    ℕ → {H : Fin r → Fin r → G → ℂ // GoodMatrix H}
  | 0 => ⟨F,hF⟩
  | n+1 => ⟨applyMatrix L e (iterate L e hF n).2,
      matrix_good L e (iterate L e hF n).2⟩

variable [LocallyCompactSpace G]

theorem propagation (e : ℝ) (hF : GoodMatrix F) :
    ∃ (S : ℕ → Set G) (A B : ℝ), 1 ≤ A ∧ 1 ≤ B ∧
      (∀ n, IsCompact (S n)) ∧ (∀ n, dg.real (S n) ≤ A * B^n) ∧
      ∀ n i j, Function.support ((iterate L e hF n).1 i j) ⊆ S n := by
  obtain ⟨T,hT,h⟩ := hF.support
  obtain ⟨S,A,B,hA,hB,h₀,hS,hm,hp,hb⟩ := chh_support dg
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace D)) hT
  refine ⟨S,A,B,hA,hB,hS,hb,?_⟩
  intro n
  induction n with
  | zero => exact fun i j ↦ (h i j).trans h₀
  | succ n ih =>
    exact fun i j ↦ shift_support L e ((iterate L e hF n).2 j) (fun a ↦ ih a j)
      (hm n) (hp n) i

omit [LocallyCompactSpace G] in
theorem contraction (hs : Hermitian L) (hL : Nonpositive dg L) (hF : GoodMatrix F) :
    ∃ e C : ℝ, 0 < e ∧ 0 ≤ C ∧ ∀ n i j,
      Real.sqrt (energy dg ((iterate L e hF n).1 i j)) ≤ C * e^n := by
  obtain ⟨e,he,h⟩ := contract dg L hs hL
  let M n j := ∑ i, energy dg ((iterate L e hF n).1 i j)
  have hM (n j) : M (n+1) j ≤ e^2 * M n j :=
    h _ _ ((iterate L e hF n).2 j) ((iterate L e hF (n+1)).2 j)
      (regular_shift dg L e ((iterate L e hF n).2 j))
  let C := ∑ j, Real.sqrt (M 0 j)
  have hC (n j) : Real.sqrt (M n j) ≤ C * e^n := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      exact Finset.single_le_sum (f := fun j ↦ Real.sqrt (M 0 j))
        (fun a _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ j)
    | succ n ih =>
      refine (Real.sqrt_le_sqrt (hM n j)).trans ?_
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq he.le,pow_succ]
      exact (mul_le_mul_of_nonneg_left ih he.le).trans_eq (by ring)
  refine ⟨e,C,he,Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _, fun n i j ↦ ?_⟩
  exact (Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun a ↦ energy dg ((iterate L e hF n).1 a j))
    (fun _ _ ↦ energy_nonneg dg _) (Finset.mem_univ i))).trans (hC n j)

end BMSZ.Analysis.Positive.CHH
