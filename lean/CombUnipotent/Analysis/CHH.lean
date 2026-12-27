import CombUnipotent.Analysis.CHHIteration
import CombUnipotent.Analysis.CHHMoment
import CombUnipotent.Analysis.CHHHolderSum
import CombUnipotent.Analysis.CHHDense

/-!
# From almost square-integrable coefficients to simultaneous weak containment

The argument works with compact sets and a left Haar measure. Neither a
decomposition of the unitary dual nor a right Haar measure is required.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology
open scoped InnerProductSpace Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {f : Fin r → G → ℂ}
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {τ : Action G Q} (hτ : ∀ z, Continuous fun g ↦ τ g z)
  [T2Space G] [LocallyCompactSpace G]

theorem integrated (L : DualTest D r) (hs : Hermitian L) (hL : Nonpositive dg L)
    (v : Fin r → Q) (hi : ∀ i j, ∀ p : ℝ, 2 < p →
      Integrable (fun g ↦ ‖coeff τ (v i) (v j) g‖ ^ p) dg)
    (F : Fin r → Fin r → G → ℂ) (hF : GoodMatrix F) :
    let w := total dg τ v F
    (L (matrix D τ hτ w w)).re ≤ 0 := by
  obtain ⟨e,C,he,hC,hE⟩ := contraction dg L hs hL hF
  obtain ⟨S,A,B,hA,hB,hS,hv,hR⟩ := propagation dg L e hF
  let u := fun n ↦ total dg τ v (iterate L e hF n).1
  refine moment L hs hτ u he hA hB
    (fun n w ↦ total_shift dg hτ L e v (iterate L e hF n).2 w) ?_
  intro p hp
  obtain ⟨c,hc,h⟩ := bound_total dg hτ v F hF.byRow hp (fun i j ↦ hi i j p hp)
  have ha : 0 ≤ 1/2 - 1/p := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp.le)
  refine ⟨c*C,mul_nonneg hc hC,fun n ↦ ?_⟩
  refine (h (S n) (hS n) _ (iterate L e hF n).2.byRow (hR n) (C*e^n)
    (by positivity) (hE n)).trans ?_
  rw [← mul_assoc c C (e^n)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg (hv n) ha) (by positivity)

include hτ in
/-- Theorem 1 of Cowling--Haagerup--Howe in the form used in Lemma 6.13. -/
theorem weak : CHH88 dg τ (WeakRegular dg τ) := by
  intro S hd h
  apply weak_of_test dg hτ
  intro D _ r L hs hL
  refine dense dg hτ S hd L ?_
  intro v F hF
  exact integrated dg hτ L hs hL (fun i ↦ v i)
    (fun i j ↦ mixed hτ h (v i) (v j)) F (fun i j ↦ hF j i)

end BMSZ.Analysis.Positive.CHH
