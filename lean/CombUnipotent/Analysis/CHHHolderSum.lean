import CombUnipotent.Analysis.CHHSum
import CombUnipotent.Analysis.CHHHolderVector

/-!
# A uniform Hölder estimate for finitely many mixed coefficients

Choose one constant per row and pair of column indices, then sum over
the finite index set. This also covers the empty matrix.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory
open scoped InnerProductSpace

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [NormedAddCommGroup Q]
  [InnerProductSpace ℂ Q] [CompleteSpace Q] {τ : Action G Q} {r : ℕ}

theorem bound_total (dg : Measure G) [dg.IsHaarMeasure]
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (v : Fin r → Q)
    (F : Fin r → Fin r → G → ℂ) (hF : ∀ i, Good (F i)) {p : ℝ} (hp : 2 < p)
    (hi : ∀ i j, Integrable (fun g ↦ ‖coeff τ (v i) (v j) g‖ ^ p) dg) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : Set G), IsCompact S → ∀ f : Fin r → Fin r → G → ℂ,
      (∀ i, Good (f i)) → (∀ i j, Function.support (f i j) ⊆ S) →
      ∀ B : ℝ, 0 ≤ B → (∀ i j, Real.sqrt (energy dg (f i j)) ≤ B) →
      ‖dot (total dg τ v F) (total dg τ v f)‖ ≤ A * B * (dg.real S) ^ (1/2-1/p) := by
  choose C hn hC using fun i j k ↦ chh_holder dg hτ (v j) (v k) hp (hi j k) (hF i j)
  refine ⟨∑ i, ∑ j, ∑ k, C i j k,Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hn i j k,?_⟩
  intro S hS f hf hs B _ hb
  simp only [dot,total,sum_inner]
  simp only [inner_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  exact (hC i j k S hS (f i k) (hf i k).1 (hs i k)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i k) (hn i j k))
      (Real.rpow_nonneg measureReal_nonneg _))

end BMSZ.Analysis.Positive.CHH
