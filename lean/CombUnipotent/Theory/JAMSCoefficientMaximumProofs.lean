import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Normalization and the second derivative test for a compact coefficient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.CompactTest
open Set Filter
open scoped Topology

theorem coefficient_real_derivative {f : ℝ → ℂ} {y : ℂ} {t : ℝ} (hf : HasDerivAt f y t) :
    HasDerivAt (fun s ↦ (f s).re) y.re t := by exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

theorem peak_first_derivative {f : ℝ → ℝ} {y : ℝ} (hf : HasDerivAt f y 0) (hm : ∀ t, f t ≤ f 0) :
    y = 0 := by
  have h : IsLocalMax f 0 := Filter.Eventually.of_forall hm
  exact h.hasDerivAt_eq_zero hf

theorem peak_interval_contradiction {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hm : ∀ t, f t ≤ f 0) {t : ℝ} (ht : 0 < t) (hp : ∀ x ∈ Ioo 0 t, 0 < g x) :
    False := by
  have h : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨x, hx, hxe⟩ :=
    exists_hasDerivAt_eq_slope f g ht h.continuousOn (fun x _ => hf x)
  apply (not_le_of_gt (hp x hx))
  rw [hxe]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm t)) (sub_nonneg.mpr ht.le)

theorem square_scalar_sign {ι : Type} [Fintype ι] {z : ℂ} (f : ι → ℂ) (he : (∑ i, f i) = z)
    (h : ∀ i, (f i).re ≤ 0) :
    z.re ≤ 0 := by
  rw [← he, Complex.re_sum]
  exact Finset.sum_nonpos fun i _ => h i

end BMSZ.Theory.Paper.JAMS.CompactTest
