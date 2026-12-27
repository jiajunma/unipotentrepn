import CombUnipotent.Analysis.CHHMatrix

/-!
# Energy control for the compact tests of the regular representation

The sup norm on the finite matrix is controlled by the sum of the vector
energies. In particular the real part of a bounded functional on the
diagonal lies between plus and minus its norm times that energy.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {D : Set G} [CompactSpace D] {r : ℕ}

theorem regCoeff_energy {f h : G → ℂ}
    (hf : Continuous f ∧ HasCompactSupport f) (hh : Continuous h ∧ HasCompactSupport h)
    (g : G) : ‖regCoeff dg f h g‖ ≤ (energy dg f + energy dg h)/2 := by
  have hi {a : G → ℂ} (ha : Continuous a ∧ HasCompactSupport a) :
      Integrable (fun x ↦ ‖a x‖ ^ 2) dg := by
    apply (ha.1.norm.pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (show IsCompact (tsupport a) from ha.2)
    intro x hx
    have h : a x = 0 := not_ne_iff.mp fun h ↦ hx (subset_tsupport a h)
    simp [h]
  have h₁ := hi hf
  have h₂ := (hi hh).comp_mul_left g⁻¹
  rw [regCoeff]
  refine (norm_integral_le_of_norm_le ((h₁.add h₂).div_const 2)
    (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · simp only [norm_mul,norm_star,Pi.add_apply]
    nlinarith [sq_nonneg (‖f x‖ - ‖h (g⁻¹ * x)‖)]
  · simp only [Pi.add_apply,energy,integral_div,integral_add h₁ h₂,
      integral_mul_left_eq_self (fun x ↦ ‖h x‖ ^ 2) g⁻¹]

theorem regular_norm {f : Fin r → G → ℂ} (hf : Good f) :
    ‖regular D dg hf hf‖ ≤ ∑ i, energy dg (f i) := by
  have hn : 0 ≤ ∑ i, energy dg (f i) := Finset.sum_nonneg fun _ _ ↦ energy_nonneg _ _
  have hb (i : Fin r) : energy dg (f i) ≤ ∑ j, energy dg (f j) :=
    Finset.single_le_sum (f := fun j ↦ energy dg (f j)) (fun _ _ ↦ energy_nonneg _ _)
      (Finset.mem_univ i)
  refine (pi_norm_le_iff_of_nonneg hn).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg hn).mpr fun j ↦ (ContinuousMap.norm_le _ hn).mpr fun g ↦ ?_
  exact (regCoeff_energy dg (hf i) (hf j) g).trans (by linarith [hb i,hb j])

theorem regular_test_bound (L : DualTest D r) {f : Fin r → G → ℂ} (hf : Good f) :
    |(L (regular D dg hf hf)).re| ≤ ‖L‖ * ∑ i, energy dg (f i) :=
  (Complex.abs_re_le_norm _).trans ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (regular_norm dg hf) (norm_nonneg _)))

end BMSZ.Analysis.Positive.CHH
